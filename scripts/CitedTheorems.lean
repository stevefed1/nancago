import Nancago

/-!
# Ground-rules audit: which complex-number theorems does each proof cite?

The Lang files prove results "from the definitions": they may unfold definitions, use
facts about real numbers, and cite earlier results of our own, but not Mathlib's
theorems about `ℂ`. This command checks that by inspecting each proof term and listing
the Mathlib theorems it cites that concern complex numbers or conjugation. Definitions
and instances are allowed, and so are theorems about `ℝ` and our own results.

Usage: `lake env lean scripts/CitedTheorems.lean`. An empty list means the proof
follows the ground rules. `example`s (used for "Mathlib's view" asides) have no name
and are not checked.
-/

open Lean Elab Command

def isSuspect (n : Name) : Bool :=
  let s := n.toString
  !(`Nancago).isPrefixOf n && !(`Real).isPrefixOf n &&
    (s.startsWith "Complex." || s.startsWith "map_" || (s.splitOn "conj").length > 1 ||
     (s.splitOn "star").length > 1 || (s.splitOn "Star").length > 1)

elab "#cited_theorems " ns:ident : command => do
  let env ← getEnv
  let mut clean : Nat := 0
  for (n, ci) in env.constants.toList do
    if ns.getId.isPrefixOf n then
      if let some v := ci.value? (allowOpaque := true) then
        let cited := v.getUsedConstants.filter fun c =>
          (env.find? c).any (·.isTheorem) && isSuspect c
        -- instances about ordered real numbers are fine
        let cited := cited.filter fun c => c != ``StarOrderedRing.toExistsAddOfLE
        if cited.isEmpty then clean := clean + 1
        else logWarning m!"{n} cites {cited.toList}"
  logInfo m!"{clean} declarations under {ns.getId} follow the ground rules"

#cited_theorems Nancago.Lang.ComplexAnalysis.Ch01
