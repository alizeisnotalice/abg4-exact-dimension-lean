module

public import ABG4.R42QuarterParentReceipt

@[expose] public section
namespace ABG4.R42QuarterParent

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Parent
  ABG4.FixedR42ParentGraph ABG4.RowReplay ABG4.ModalPartialJet Finset
open scoped BigOperators

/-- A replayed entry with its separately checked numerical vertical floor. -/
structure MergeEntry where
  candidate : Candidate
  boxes : Fixed precision × Fixed precision
  checked : CheckedCell candidate boxes
  vertical : (denom precision : ℤ) ≤ 8*(parentRaw candidate eZ).lo

/-- The ordered row `i` of the merged ledger starts at representative `(i,i)`. -/
structure MergeTable where
  rows : ℕ → Array MergeEntry
  fallback : MergeEntry

def MergeTable.slot (M : MergeTable) (r : ParentIndex) : MergeEntry :=
  (M.rows r.1)[r.2-r.1]?.getD M.fallback

def MergeTable.candidate (M : MergeTable) (r : ParentIndex) : Candidate := (M.slot r).candidate

def MergeTable.boxes (M : MergeTable) (r : ParentIndex) : Fixed precision × Fixed precision :=
  (M.slot r).boxes

/-- Check the literal addresses of one triangular row. -/
def MergeTable.indexRow (M : MergeTable) (i : ℕ) : Prop :=
  ∀ k ∈ List.range (128-2*i),
    (M.candidate (i,i+k)).cell.i = i ∧ (M.candidate (i,i+k)).cell.j = i+k

instance (M : MergeTable) (i : ℕ) : Decidable (M.indexRow i) := by
  unfold MergeTable.indexRow
  infer_instance

/-- Check both exact overlap directions for an actual torus row. -/
def MergeTable.edgeRow (M : MergeTable) (i : ℕ) : Prop :=
  ∀ j ∈ List.range 128,
    ShareGuard (M.candidate (representative (i,j))) (M.candidate (representative (i,(j+1)%128))) ∧
    ShareGuard (M.candidate (representative (i,j))) (M.candidate (representative ((i+1)%128,j)))

instance (M : MergeTable) (i : ℕ) : Decidable (M.edgeRow i) := by
  unfold MergeTable.edgeRow
  infer_instance

/-- Every representative and every actual edge of the merged table is checked
in bounded rows. This assembles the exact graph inputs without replaying analytic cells. -/
def MergeTable.parentGuards (M : MergeTable) (hIndex : ∀ i < 64, M.indexRow i)
    (hEdge : ∀ i < 128, M.edgeRow i) : ParentGuards where
  candidate := M.candidate
  boxes := M.boxes
  index := by
    rintro ⟨i,j⟩ h
    have hi := (canonical_indices h).1
    rcases h with ⟨hij,hs⟩
    have hrange : j-i ∈ List.range (128-2*i) := List.mem_range.mpr (by omega)
    have H := hIndex i hi (j-i) hrange
    rwa [show i+(j-i) = j by omega] at H
  checked := fun r _ => (M.slot r).checked
  horizontal := fun i hi j hj => (hEdge i hi j (List.mem_range.mpr hj)).1
  verticalEdge := fun i hi j hj => (hEdge i hi j (List.mem_range.mpr hj)).2

theorem MergeTable.vertical (M : MergeTable) (r : ParentIndex) :
    (denom precision : ℤ) ≤ 8*(parentRaw (M.candidate r) eZ).lo := (M.slot r).vertical

/-- Summing the literal fourth sizes along an actual row is inexpensive and
uses the corresponding representative for each actual tile. -/
def MergeTable.fourthRow (M : MergeTable) (i : ℕ) : ℤ :=
  ∑ j ∈ range 128, let w := M.boxes (representative (i,j)); absMax w.1+absMax w.2

theorem MergeTable.fourthBudget (M : MergeTable) (hIndex : ∀ i < 64, M.indexRow i)
    (hEdge : ∀ i < 128, M.edgeRow i) (bounds : ℕ → ℤ)
    (hRow : ∀ i < 128, M.fourthRow i ≤ bounds i)
    (hSum : (∑ i ∈ range 128, bounds i) ≤ (2900 : ℤ)*128^2*denom precision) :
    FourthBudget (M.parentGuards hIndex hEdge) := by
  unfold FourthBudget
  change (∑ r ∈ quarterParents, ((parentOrbit r).card : ℤ) *
    (absMax (M.boxes r).1+absMax (M.boxes r).2)) ≤ _
  rw [← sum_representatives (fun r => absMax (M.boxes r).1+absMax (M.boxes r).2)]
  exact (sum_le_sum fun i hi => hRow i (mem_range.mp hi)).trans hSum

#print axioms MergeTable.parentGuards
#print axioms MergeTable.vertical
#print axioms MergeTable.fourthBudget

end ABG4.R42QuarterParent
