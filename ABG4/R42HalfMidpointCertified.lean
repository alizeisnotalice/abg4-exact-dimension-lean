module

public import ABG4.R42HalfMidpointFold
public import ABG4.R42HalfMidpointRows.Certified

@[expose] public section

namespace ABG4.R42HalfMidpointCertified

open Finset Set
open scoped BigOperators
open ABG4.DyadicInterval ABG4.FixedR42Parent ABG4.FixedR42RowCache ABG4.FoldedParent
  ABG4.IntegerRectSlabs ABG4.MaterializedPhase256 ABG4.Periodic
  ABG4.PeriodicTensorPeano4 ABG4.R42CatalogAssembly ABG4.R42FourthQuadrature
  ABG4.R42HalfMidpointBudget ABG4.R42HalfMidpointFold
  ABG4.R42HalfMidpointRows.Certified ABG4.R42PointRows ABG4.RowReplay

theorem guards (K : Catalog)
    (hfit : ∀ i < 128, ∀ s ∈ rows i,
      FineContainment (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s) :
    HalfMidpointGuards K rows totals :=
  ⟨checked, hfit, budget_checked⟩

/-- The frozen first-half receipts and the exact doubled budget supply the
original midpoint bound on the actual parent-selected graph. -/
theorem midpoint (K : Catalog) {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (ht : FoldedHeight K T) (href : ∀ q, T (mirrorPhase q) = T q)
    (hfit : ∀ i < 128, ∀ s ∈ rows i,
      FineContainment (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 :=
  midpoint_of_half_real_rows totals href
    (half_row_real_sum K rows totals (guards K hfit) hz ht) budget_checked

/-- The same frozen bound can be attached using independently reconstructed
real parent slabs. -/
theorem midpoint_of_slabs {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (href : ∀ q, T (mirrorPhase q) = T q)
    (hslab : ∀ i < 128, ∀ s ∈ rows i, ∃ (p : Candidate) (C : Set Phase) (d : ℝ),
      FineContainment p s ∧ Slab C (q48 p.cell.lo) (q48 p.cell.hi) d ∧
      center s.input.cell.i s.input.cell.j ∈ C ∧
      T (center s.input.cell.i s.input.cell.j) ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 :=
  midpoint_of_half_real_rows totals href
    (fun i hi => row_real_sum_of_local_slabs (checked i hi) hz (hslab i hi)) budget_checked

#print axioms guards
#print axioms midpoint
#print axioms midpoint_of_slabs

end ABG4.R42HalfMidpointCertified
