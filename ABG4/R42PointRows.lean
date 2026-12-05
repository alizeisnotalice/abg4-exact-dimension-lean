module

public import ABG4.FixedR42MixedBudget

@[expose] public section
namespace ABG4.R42PointRows

open Set Finset
open scoped BigOperators
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Parent ABG4.FixedR42Center ABG4.FixedR42Cell ABG4.FixedR42Entropy ABG4.FixedR42MixedBudget
  ABG4.FixedCenteredRaw ABG4.MaterializedPhase256 ABG4.ModalPartialJet ABG4.Periodic ABG4.RowReplay

structure Sample where
  input : Candidate
  box : Fixed precision

def index (s : Sample) : ℕ × ℕ := (s.input.cell.i,s.input.cell.j)

def upper (s : Sample) : ℤ := s.box.hi

/-- The fine nodes enclose only vertical depth at a single exact phase. -/
def pointKeys : List Index :=
  ([zero,eU,eV,eZ].flatMap fun a => [a,a.upZ,a.upZ.upZ]).eraseDups

def endpointFast (c : Candidate) (z : ℤ) : Fixed precision :=
  let Z := exact48 (z-c.cell.z)
  widenUnits (midpointPoly (jetAt c) zero Z)
    (fixedTail (prepareTail rateInput weightInput (Lower c) zeroFixed zeroFixed Z) zero)

theorem endpointFast_eq (c : Candidate) (z : ℤ) :
    endpointFast c z = endpointValue c.cell (jetAt c) (Lower c) z := by
  simp only [endpointFast, endpointValue, rawFixed, enclosure, midpointPoly_eq]

def FastPoint (s : Sample) : Prop :=
  let c := s.input
  0 < c.cell.lo ∧ c.cell.lo < c.cell.z ∧ c.cell.lo ≤ c.cell.mlo ∧
    c.cell.mlo ≤ c.cell.mhi ∧ c.cell.mhi ≤ c.cell.hi ∧
    (endpointFast c c.cell.mlo).hi < 0 ∧ 0 < (endpointFast c c.cell.mhi).lo ∧
    midpointDensityFast c = some s.box

instance (s : Sample) : Decidable (FastPoint s) := by unfold FastPoint; infer_instance

theorem pointGuard_of_fast (s : Sample) (p : Candidate)
    (hData : DataGuard s.input) (h : FastPoint s)
    (hlo : p.cell.lo ≤ s.input.cell.mlo) (hhi : s.input.cell.mhi ≤ p.cell.hi) :
    PointGuard s.input p s.box := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact ⟨hData,h₀,h₁,⟨h₂,h₃,h₄,endpointFast_eq _ _ ▸ h₅,endpointFast_eq _ _ ▸ h₆⟩,hlo,hhi,h₇⟩

/-- The exact index list certifies that the supplied chunks cover every column
in this row exactly once before the arithmetic upper endpoints are summed. -/
structure CheckedRow (i : ℕ) (samples : List Sample) (total : ℤ) : Prop where
  indices : samples.map index = (List.range 256).map (fun j => (i,j))
  points : ∀ s ∈ samples, FastPoint s
  data : ∀ s ∈ samples, DataGuard s.input
  sum : (samples.map upper).sum = total

/-- This endpoint applies the integer point budget to the original entropy
density on the selected mixed-grid graph. -/
theorem CheckedRow.actual_sum {i : ℕ} {samples : List Sample} {total : ℤ}
    (h : CheckedRow i samples total) (parent : ℕ → Candidate)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (hparents : ∀ s ∈ samples,
      let p := parent (s.input.cell.j / 2)
      ParentData p ∧ ParentGeometry p ∧ p.cell.lo ≤ s.input.cell.mlo ∧
        s.input.cell.mhi ≤ p.cell.hi ∧ (center s.input.cell.i s.input.cell.j) ∈ parentCell p.cell ∧
        T (center s.input.cell.i s.input.cell.j) ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ) ≤ (total : ℝ) := by
  have node (s : Sample) (hs : s ∈ samples) :
      H T (center s.input.cell.i s.input.cell.j) * (denom precision : ℝ) ≤ (upper s : ℝ) := by
    let p := parent (s.input.cell.j/2)
    obtain ⟨hp,hg,hlo,hhi,hp0,ht⟩ := hparents s hs
    exact (point_sound s.input p (pointGuard_of_fast s p (h.data s hs) (h.points s hs) hlo hhi)
      hp hg hz hp0 ht).2
  have hadd (xs : List Sample) (hx : ∀ s ∈ xs, s ∈ samples) :
      (xs.map (fun s => H T (center s.input.cell.i s.input.cell.j))).sum * (denom precision : ℝ) ≤
        ((xs.map upper).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons s ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      exact add_le_add (node s (hx s List.mem_cons_self)) (ih fun t ht => hx t (List.mem_cons_of_mem _ ht))
  have ht := hadd samples (fun _ hs => hs)
  have he : (samples.map fun s => H T (center s.input.cell.i s.input.cell.j)).sum =
      ∑ j ∈ range 256, H T (center i j) := by
    have hl := congrArg (fun xs : List (ℕ × ℕ) => (xs.map fun r => H T (center r.1 r.2)).sum) h.indices
    simp only [List.map_map, Function.comp_def, index] at hl
    have erange (n : ℕ) : (List.range n).toFinset = range n := by
      ext j
      simp
    rw [hl, list_sum_eq_finset _ List.nodup_range, erange]
  rwa [he, h.sum] at ht

end ABG4.R42PointRows
