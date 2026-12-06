module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ABG5
open Set MeasureTheory

abbrev Grid (d : ℕ) := Fin d → ℤ

noncomputable def cell {d : ℕ} (s : ℝ) (x : Fin d → ℝ) : Grid d := fun i => ⌊x i / s⌋

def adjacent {d : ℕ} (z : Grid d) : Finset (Grid d) :=
  Fintype.piFinset (fun i => Finset.Icc (z i-1) (z i+1))

theorem adjacent_count {d : ℕ} (z : Grid d) : (adjacent z).card = 3^d := by
  rw [adjacent, Fintype.card_piFinset]
  have h (i : Fin d) : (Finset.Icc (z i-1) (z i+1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  simp [h]

theorem cell_adjacent {d : ℕ} {s : ℝ} (hs : 0 < s) {x y : Fin d → ℝ}
    (hc : ∀ i, |x i-y i| ≤ s) : cell s x ∈ adjacent (cell s y) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hc i)
  have hl : (y i-s)/s ≤ x i/s := (div_le_div_iff_of_pos_right hs).mpr (by linarith)
  have hr : x i/s ≤ (y i+s)/s := (div_le_div_iff_of_pos_right hs).mpr (by linarith)
  rw [sub_div, div_self hs.ne'] at hl
  rw [add_div, div_self hs.ne'] at hr
  exact Finset.mem_Icc.mpr ⟨by simpa [cell] using Int.floor_le_floor hl,
    by simpa [cell] using Int.floor_le_floor hr⟩

/-- Coarse concentration transfers through any coupling. Half-open grid cells
are identified by their floor index; atoms on walls are included. -/
theorem grid_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {s : ℝ} (hs : 0 < s) (X Y : Ω → Fin d → ℝ)
    (S : Finset (Grid d)) {k : ℕ} (hS : S.card ≤ k) {m ε : ENNReal}
    (hX : ∀ T : Finset (Grid d), T.card ≤ k * 3^d →
      μ {ω | cell s (X ω) ∈ T} ≤ m)
    (hbad : μ {ω | ¬ ∀ i, |X ω i - Y ω i| ≤ s} ≤ ε) :
    μ {ω | cell s (Y ω) ∈ S} ≤ m+ε := by
  classical
  let T := S.biUnion adjacent
  have ht : T.card ≤ k * 3^d := (Finset.card_biUnion_le_card_mul S adjacent _
    (fun z _ => (adjacent_count z).le)).trans (Nat.mul_le_mul_right _ hS)
  have hcover : {ω | cell s (Y ω) ∈ S} ⊆
      {ω | cell s (X ω) ∈ T} ∪ {ω | ¬ ∀ i, |X ω i-Y ω i| ≤ s} := by
    intro ω h
    by_cases hg : ∀ i, |X ω i-Y ω i| ≤ s
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨cell s (Y ω), h, cell_adjacent hs hg⟩)
    · exact Or.inr hg
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add (hX T ht) hbad))

end ABG5
