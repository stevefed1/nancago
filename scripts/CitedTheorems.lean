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

def isSuspect (n : Name) : Bool :=
  let s := n.toString
  !(`Nancago).isPrefixOf n && !(`Real).isPrefixOf n &&
    (s.startsWith "Complex." || s.startsWith "map_" || (s.splitOn "conj").length > 1 ||
     (s.splitOn "star").length > 1 || (s.splitOn "Star").length > 1)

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
        let cited := v.getUsedConstants.filter fun c =>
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
-- Lang I §3: nothing exempt.
#cited_theorems Nancago.Lang.ComplexAnalysis.Ch01 except
  mathlibModel repr_eq conj_eq cabs_eq ofReal_ofNat inv_one_add_I algHom_apply algHom_cases
  expi_eq cexp_eq
