import Nancago

/-!
# Ground-rules audit: which complex-number theorems does each proof cite?

The Lang files prove results "from the definitions": they may unfold definitions, use
facts about real numbers, and cite earlier results of our own, but not Mathlib's
theorems about `ℂ`. This command checks that by inspecting each proof term and listing
the Mathlib theorems it cites that concern complex numbers or conjugation. Definitions
and instances are allowed, and so are theorems about `ℝ` and our own results.

Usage: `lake env lean scripts/CitedTheorems.lean`. Each `#cited_theorems ns except …`
line audits one namespace. The names after `except` are declarations that are *meant*
to use Mathlib, such as a section proving that Mathlib's `ℂ` is a model of an author's
axioms. Keep a comment saying why each one is exempt. `example`s (used for "Mathlib's
view" asides) have no name and are not checked.
-/

open Lean Elab Command

/-- Lean's names for auxiliary declarations of the book, such as
`_private.Nancago.….foo._proof_1`: proofs split off from a declaration of ours. -/
def isOwnAux (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "Nancago").length > 1 && (n.isInternal || (s.splitOn "_proof").length > 1)

def isSuspect (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "Nancago").length == 1 && !(`Real).isPrefixOf n &&
    (s.startsWith "Complex." || s.startsWith "map_" || (s.splitOn "conj").length > 1 ||
     (s.splitOn "star").length > 1 || (s.splitOn "Star").length > 1 ||
     -- Mathlib's analysis: limits, topology, completeness. The chapters may use
     -- completeness of ℝ only through `Reals.*` in Prerequisites.lean.
     ["Filter.", "Metric.", "Topology", "IsCompact", "Tendsto", "tendsto", "Cauchy",
      "cauchy", "sSup", "sInf", "Bornology", "closure", "IsOpen", "IsClosed"].any
        fun p => (s.splitOn p).length > 1)

syntax "#cited_theorems " ident (" except" (ppSpace ident)+)? : command

elab_rules : command
  | `(#cited_theorems $ns:ident $[except $ex*]?) => do
  let env ← getEnv
  let exempt : List Name := (ex.getD #[]).toList.map (·.getId)
  let mut clean : Nat := 0
  for (n, ci) in env.constants.toList do
    if ns.getId.isPrefixOf n && !n.isInternal && !exempt.any (·.isSuffixOf n) then
      if let some v := ci.value? (allowOpaque := true) then
        -- instances are typeclass plumbing (e.g. order structure used by `nlinarith`),
        -- not cited theorems
        -- the constants the proof refers to, looking inside our auxiliary proofs
        let mut seen : NameSet := {}
        let mut todo := v.getUsedConstants.toList
        let mut all : Array Name := #[]
        while !todo.isEmpty do
          let c := todo.head!
          todo := todo.tail!
          if seen.contains c then continue
          seen := seen.insert c
          all := all.push c
          if isOwnAux c then
            if let some v' := (env.find? c).bind (·.value? (allowOpaque := true)) then
              todo := v'.getUsedConstants.toList ++ todo
        let cited := all.filter fun c =>
          (env.find? c).any (·.isTheorem) && isSuspect c && !Meta.isInstanceCore env c
        if cited.isEmpty then clean := clean + 1
        else logWarning m!"{n} cites {cited.toList}"
  logInfo m!"{clean} declarations under {ns.getId} follow the ground rules"

-- Lang, Complex Analysis, Ch. I §1. Exempt: the section proving Mathlib's ℂ is a model
-- of Lang's axioms (mathlibModel and its bridge lemmas). `ofReal_ofNat` and
-- `inv_one_add_I` cite `map_ofNat`/`map_one` for the map ℝ → C, which is Lang's
-- condition 1 (real arithmetic is preserved). In the coda, `algHom_apply` and
-- `algHom_cases` cite `map_add`/`map_mul`/`map_neg`/`map_one` for a homomorphism φ
-- between models: preserving these is what "homomorphism" means.
-- Lang I §2: `expi_eq` and `cexp_eq` are bridge lemmas to Mathlib's `Complex.exp`.
-- Lang I §3, §4: nothing exempt.
-- Lang I §5: `inv_eq_inv` and `hasDeriv_iff` are bridge lemmas to Mathlib's `x⁻¹` and
-- `HasDerivAt`.
-- Lang I §6: nothing exempt (the Mathlib's view aside is an `example`).
-- Lang I §7: nothing exempt (the Mathlib's view asides are `example`s).
#cited_theorems Nancago.Lang.ComplexAnalysis.Ch01 except
  mathlibModel repr_eq conj_eq cabs_eq ofReal_ofNat inv_one_add_I algHom_apply algHom_cases
  expi_eq cexp_eq inv_eq_inv hasDeriv_iff

-- Lang II §1. Exempt: the appendix carrying the laws of arithmetic over from Mathlib's
-- power series (`commRing`, `toPS_pow`: Lang omits this "elementary algebra"). The
-- examples `inv_cosT`, `sinT_eq`, `inv_sinT_div_T` cite `map_zero`/`map_one` for the map
-- ℝ → C, which is Lang's condition 1 (as for `ofReal_ofNat` in Ch. I).
-- Lang II §2: nothing exempt (the Mathlib's view asides are `example`s).
-- Lang II §3: nothing exempt (the Mathlib's view asides are `example`s).
-- Lang II §4: the worked example `expansion_sq_div` cites `map_zero`/`map_one`/`map_neg`
-- for the map ℝ → C (Lang's condition 1), like `inv_cosT` in §1.
-- Lang II §5: nothing exempt.
-- Lang II §6: `powSubOne_eq` and `exists_local_iso_pow` cite `map_*` for the ring
-- homomorphisms `ofPolyHom` and `constHom` of §1, whose laws §1 proves.
-- Lang II §7: nothing exempt.
#cited_theorems Nancago.Lang.ComplexAnalysis.Ch02 except
  commRing toPS_pow inv_cosT sinT_eq inv_sinT_div_T expansion_sq_div
  powSubOne_eq exists_local_iso_pow
