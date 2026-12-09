import Nancago

/-!
# Dependency graph of the book

Prints, as one line of JSON, every named declaration under `Nancago` with its source
file, its line, and the other `Nancago` declarations it *uses*: for a theorem, the facts
its proof cites; for a definition, the definitions it is built from. `scripts/weave.py` turns this into "Uses / Used by" links in `book/`.

Auxiliary declarations that Lean generates behind the scenes (`foo._proof_1`,
`foo.eq_1`, …) have no source position; a reference to one counts as references to
whatever *it* refers to. A structure's fields (such as `LangComplex.i_mul_i`) are
declarations with positions, so the axioms of an interface show up as dependencies.

Usage: `lake env lean scripts/Deps.lean`. This file is deliberately not a `module`, so
that it sees proof bodies.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mine (n : Name) : Bool := (`Nancago).isPrefixOf n
  -- recursors and the like are generated machinery; a class or structure is "used"
  -- by building one (its constructor), not by mentioning it as a hypothesis
  let machinery (n : Name) : Bool :=
    isAuxRecursor env n || isNoConfusion env n || (env.find? n).any fun
      | .recInfo _ | .inductInfo _ => true | _ => false
  let mut pos : Std.HashMap Name (String × Nat) := {}
  for (n, _) in env.constants.toList do
    if mine n && !n.isInternal then
      if let some r ← liftCoreM (findDeclarationRanges? n) then
        if let some idx := env.getModuleIdxFor? n then
          pos := pos.insert n (toString env.header.moduleNames[idx.toNat]!, r.selectionRange.pos.line)
  -- which of them are facts (theorems, or Prop-valued fields such as `i_mul_i`)
  let mut facts : NameSet := {}
  for (n, _) in pos.toList do
    if let some ci := env.find? n then
      if ← liftTermElabM (Meta.isProp ci.type) then facts := facts.insert n
  -- The declarations a constant refers to, looking through auxiliary ones. A proof
  -- "uses" the facts it cites; a definition "uses" the definitions it is built from.
  -- (That a theorem's statement mentions `conj`, say, is what it is about, not a use.)
  let wanted (root c : Name) : Bool := facts.contains c || !facts.contains root
  let rec refs (fuel : Nat) (root n : Name) : NameSet := Id.run do
    let some ci := env.find? n | return {}
    let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map
      (·.getUsedConstants) |>.getD #[])
    let mut out : NameSet := {}
    for c in used do
      if c == n || !mine c then continue
      if let some (.ctorInfo ci) := env.find? c then
        if wanted root ci.induct then out := out.insert ci.induct
      else if machinery c then continue
      else if pos.contains c then
        if wanted root c then out := out.insert c
      else if let fuel' + 1 := fuel then
        for d in refs fuel' root c do out := out.insert d
    return out
  let isCtor (n : Name) : Bool := (env.find? n).any (·.isCtor)
  let shown := pos.toList.filter fun (n, _) => !machinery n || (env.find? n).any (·.isInductive)
  let entries := shown.filter (!isCtor ·.1) |>.map fun (n, (mod, line)) =>
    Json.mkObj [("name", toString n), ("module", mod), ("line", line),
      ("uses", toJson ((refs 8 n n).erase n |>.toList.map toString))]
  IO.println (Json.arr entries.toArray).compress
