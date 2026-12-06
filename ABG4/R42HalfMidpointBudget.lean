module

public import ABG4.PointRows.FullLedger

@[expose] public section

namespace ABG4.R42HalfMidpointBudget

open ABG4.DyadicInterval ABG4.FixedR42Inputs Finset
open scoped BigOperators

set_option maxRecDepth 30000

def totals (i : ℕ) : ℤ := ABG4.R42PointRows.FullLedger.totals.getD i 0

theorem doubled_total : (2 * ∑ i ∈ range 128, totals i) =
    (-281289511805146537220469676 : ℤ) := by decide +kernel

theorem budget_checked :
    (2 * ∑ i ∈ range 128, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision := by
  rw [doubled_total]
  decide +kernel

#print axioms doubled_total
#print axioms budget_checked

end ABG4.R42HalfMidpointBudget
