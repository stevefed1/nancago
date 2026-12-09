import Lean

/-!
# Elaboration extractor: goal states and name references

Elaborates a Lean file and prints, as one line of JSON, what an editor would show:

* `steps`: every tactic step with the goals before and after it, the declaration it is
  part of, and the book's own constants mentioned in those goals (so the weaver can see
  which definitions a `change` unfolded);
* `refs`: every name written in the source, with what it refers to. For a constant: its
  module, its line there, its signature and whether it is a theorem. For a local
  variable: its type. The weaver turns these into links and hover text.

Usage: `lake env lean --run scripts/GoalStates.lean Nancago/Primer.lean`
-/

open Lean Elab Meta

structure Step where
  kind : String
  decl : String
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  before : List String
  after : List String
  beforeConsts : List String
  afterConsts : List String
  deriving ToJson

structure Ref where
  line : Nat
  col : Nat
  endCol : Nat
  decl : String
  /-- the constant referred to, or "" for a local variable -/
  name : String
  /-- the module defining the constant ("" if it is defined in this file) -/
  module : String
  /-- the line of the definition (0 if unknown) -/
  defLine : Nat
  /-- hover text: the signature of a constant, or `x : T` for a local -/
  hover : String
  isTheorem : Bool
  deriving ToJson

def ppGoals (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (List String) :=
  goals.mapM fun g => do
    let fmt ← ({ ctx with mctx } : ContextInfo).runMetaM {} (ppGoal g)
    return fmt.pretty 90

/-- The book's own constants mentioned in the goals (targets and hypotheses). -/
def goalConsts (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (List String) := do
  let names ← ({ ctx with mctx } : ContextInfo).runMetaM {} do
    let mut out : NameSet := {}
    for g in goals do
      let some decl := (← getMCtx).findDecl? g | continue
      let mut es := #[decl.type]
      for h in decl.lctx do
        unless h.isImplementationDetail do es := es.push h.type
      for e in es do
        for c in (← instantiateMVars e).getUsedConstants do
          if (`Nancago).isPrefixOf c then out := out.insert c
    return out.toList
  return names.map toString

def declName (ctx : ContextInfo) : String := (ctx.parentDecl?.map toString).getD ""

def steps (fm : FileMap) (tree : InfoTree) : IO (Array Step) :=
  tree.foldInfoM (init := #[]) fun ctx info acc => do
    let .ofTacticInfo ti := info | return acc
    let (some s, some e) := (ti.stx.getPos? true, ti.stx.getTailPos? true) | return acc
    let s := fm.toPosition s
    let e := fm.toPosition e
    return acc.push {
      kind := toString ti.stx.getKind
      decl := declName ctx
      startLine := s.line, startCol := s.column, endLine := e.line, endCol := e.column
      before := ← ppGoals ctx ti.mctxBefore ti.goalsBefore
      after := ← ppGoals ctx ti.mctxAfter ti.goalsAfter
      beforeConsts := ← goalConsts ctx ti.mctxBefore ti.goalsBefore
      afterConsts := ← goalConsts ctx ti.mctxAfter ti.goalsAfter }

def refs (fm : FileMap) (tree : InfoTree) : IO (Array Ref) :=
  tree.foldInfoM (init := #[]) fun ctx info acc => do
    let .ofTermInfo ti := info | return acc
    -- only names the author wrote, not ones Lean inserted
    let (some s, some e) := (ti.stx.getPos? true, ti.stx.getTailPos? true) | return acc
    unless ti.stx.isIdent do return acc
    let s := fm.toPosition s
    let e := fm.toPosition e
    unless s.line == e.line do return acc
    let base : Ref := {
      line := s.line
      col := s.column
      endCol := e.column
      decl := declName ctx
      name := ""
      module := ""
      defLine := 0
      hover := ""
      isTheorem := false }
    match ti.expr.consumeMData with
    | .const n _ =>
      let env := ctx.env
      let module := match env.getModuleIdxFor? n with
        | some idx => toString env.header.moduleNames[idx.toNat]!
        | none => ""
      let (defLine, hover) ← ctx.runMetaM ti.lctx do
        let r ← findDeclarationRanges? n
        let sig ← PrettyPrinter.ppSignature n
        return (r.map (·.selectionRange.pos.line) |>.getD 0, sig.fmt.pretty 100)
      -- theorems proper, not constructors such as `Exists.intro` (from `⟨_, _⟩`)
      let isTheorem := (env.find? n).any (·.isTheorem)
      return acc.push { base with name := toString n, module, defLine, hover, isTheorem }
    | .fvar id =>
      let hover ← ctx.runMetaM ti.lctx do
        let some d := ti.lctx.find? id | return ""
        return s!"{d.userName} : {← ppExpr d.type}"
      return acc.push { base with hover }
    | _ => return acc

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: GoalStates <file.lean>"; return 2
  let input ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- import at the level an editor would, so declaration positions of imports are loaded
  let opts := Elab.inServer.set {} true
  let (env, messages) ← processHeader header opts messages inputCtx
  let commandState := { Command.mkState env messages {} with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState commandState
  let fm := inputCtx.fileMap
  let mut st := #[]
  let mut rs := #[]
  for t in s.commandState.infoState.trees do
    st := st ++ (← steps fm t)
    rs := rs ++ (← refs fm t)
  IO.println (Json.mkObj [("steps", toJson st), ("refs", toJson rs)]).compress
  return 0
