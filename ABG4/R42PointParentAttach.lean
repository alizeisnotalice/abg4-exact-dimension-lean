module

public import ABG4.R42PointRows

@[expose] public section
namespace ABG4.R42PointRows

open Set
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Parent
  ABG4.MaterializedPhase256 ABG4.Periodic ABG4.RowReplay ABG4.PeriodicTensorPeano4
  ABG4.R42FourthQuadrature ABG4.R42MixedQuadrature

/-- An accepted row fixes both components of every sample index. -/
theorem CheckedRow.belongs {i : ℕ} {samples : List Sample} {total : ℤ}
    (h : CheckedRow i samples total) {s : Sample} (hs : s ∈ samples) :
    s.input.cell.i = i ∧ s.input.cell.j < 256 := by
  have hm : index s ∈ samples.map index := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [h.indices] at hm
  obtain ⟨j,hj,hij⟩ := List.mem_map.mp hm
  have he : j = s.input.cell.j := congrArg Prod.snd hij
  exact ⟨(congrArg Prod.fst hij).symm, he ▸ List.mem_range.mp hj⟩

private theorem center_in_parent (i j : ℕ) :
    (center i j).1 ∈ tile (2*radius) (j/2) ∧ (center i j).2 ∈ tile (2*radius) (i/2) := by
  have inside (k : ℕ) : middle radius k ∈ tile radius k := by
    simp only [tile,cut,middle,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [radius_pos]
  rw [center_eq_middle]
  exact ⟨tile_subset_parent _ (inside _),tile_subset_parent _ (inside _)⟩

/-- The abstract parent evidence expected by a point row follows from the
actual parent graph, the parent indices, and integer bracket containment. -/
theorem CheckedRow.parents_of_containment {i : ℕ} (hi : i < 256)
    {samples : List Sample} {total : ℤ} (h : CheckedRow i samples total)
    (parent : ℕ → ℕ → Candidate) {T : Phase → ℝ}
    (hp : ∀ x < 128, ∀ y < 128, let c := parent x y
      c.cell.i = x ∧ c.cell.j = y ∧ ParentData c ∧ ParentGeometry c)
    (ht : ∀ x < 128, ∀ y < 128, let c := parent x y
      ∀ q ∈ parentCell c.cell, T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi))
    (hc : ∀ s ∈ samples, let c := parent (i/2) (s.input.cell.j/2)
      c.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ c.cell.hi) :
    ∀ s ∈ samples, let c := parent (i/2) (s.input.cell.j/2)
      ParentData c ∧ ParentGeometry c ∧ c.cell.lo ≤ s.input.cell.mlo ∧
        s.input.cell.mhi ≤ c.cell.hi ∧ (center s.input.cell.i s.input.cell.j) ∈ parentCell c.cell ∧
        T (center s.input.cell.i s.input.cell.j) ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi) := by
  intro s hs c
  obtain ⟨hi',hj'⟩ := h.belongs hs
  have hp0 : i/2 < 128 := by omega
  have hp1 : s.input.cell.j/2 < 128 := by omega
  obtain ⟨hx,hy,hd,hg⟩ := hp (i/2) hp0 (s.input.cell.j/2) hp1
  have q_mem : center s.input.cell.i s.input.cell.j ∈ parentCell c.cell := by
    change (center s.input.cell.i s.input.cell.j).1 ∈ tile (2*radius) (parent (i/2) (s.input.cell.j / 2)).cell.j ∧
      (center s.input.cell.i s.input.cell.j).2 ∈ tile (2*radius) (parent (i/2) (s.input.cell.j / 2)).cell.i
    rw [hx,hy,hi']
    exact center_in_parent i s.input.cell.j
  exact ⟨hd,hg,(hc s hs).1,(hc s hs).2,q_mem,ht (i/2) hp0 (s.input.cell.j/2) hp1 _ q_mem⟩

end ABG4.R42PointRows
