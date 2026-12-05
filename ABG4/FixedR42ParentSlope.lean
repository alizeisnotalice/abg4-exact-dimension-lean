module

public import ABG4.FixedR42ParentPilot
public import ABG4.SlopeBlock32

@[expose] public section
namespace ABG4.FixedR42ParentSlope

open Set ABG4.FixedR42Parent ABG4.FixedR42RowCache ABG4.FixedR42Cell ABG4.Periodic
  ABG4.RowReplay ABG4.SlopeBlockReplay ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature

/-- The certified slope on an intersecting slab applies to the same root
selected by the entropy parent slab. -/
theorem slope_on_selected_root (c : Candidate) (hd : ParentData c) (hg : ParentGeometry c)
    (d : Proposal) {D : ℚ} (hl : Result d D) {q : Phase} {t : ℝ}
    (hq : q ∈ parentCell c.cell) (hleaf : q ∈ d.phaseCell)
    (hi : max c.cell.lo d.lo ≤ min c.cell.hi d.hi)
    (ht : t ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) (hz : G q t = 0) :
    ((phaseU q t-phaseV q t/2)^2+(3/4)*phaseV q t^2)/(vertical q t)^2 < (79/100 : ℝ)^2 := by
  have cast := q48_strictMono.monotone
  have overlap : (Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi) ∩
      Icc (q48 d.lo : ℝ) (q48 d.hi)).Nonempty :=
    ⟨q48 (max c.cell.lo d.lo),
      ⟨cast (le_max_left _ _), cast (hi.trans (min_le_left _ _))⟩,
      ⟨cast (le_max_right _ _), cast (hi.trans (min_le_right _ _))⟩⟩
  obtain ⟨s,hs,hG⟩ := hl.slab.exists_root hleaf
  have hs' := Ioo_subset_Icc_self hs
  have eq := (parentSlab c hd hg).agree hl.slab hq hleaf overlap ht hs' hz hG
  exact eq.symm ▸ hl.slope q hleaf s hs'

private theorem slope_tile (d : Proposal) (q : Phase) : q ∈ d.phaseCell ↔
    q.1 ∈ tile halfWidth d.j ∧ q.2 ∈ tile halfWidth d.i := by
  have he (k : ℕ) (x : ℝ) :
      x - (gridCut k+halfWidth) ∈ Icc (-halfWidth) halfWidth ↔ x ∈ tile halfWidth k := by
    simp only [tile,cut,gridCut,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  exact and_congr (he d.j q.1) (he d.i q.2)

private theorem slope_tile_subset_parent (i : ℕ) : tile halfWidth i ⊆ tile (2*radius) (i/8) := by
  have h₀ : (8 : ℝ) * ((i/8 : ℕ) : ℝ) ≤ (i : ℝ) := by
    exact_mod_cast (show 8*(i/8) ≤ i by omega)
  have h₁ : ((i + 1 : ℕ) : ℝ) ≤ 8 * ((i/8+1 : ℕ) : ℝ) := by
    exact_mod_cast (show i + 1 ≤ 8*(i/8+1) by omega)
  have he : 2 * radius = 8 * halfWidth := by unfold radius halfWidth; ring
  unfold tile cut
  rw [he]
  refine Icc_subset_Icc ?_ ?_
  · convert mul_le_mul_of_nonneg_left h₀ (by linarith [halfWidth_pos] : 0 ≤ 2*halfWidth) using 1
    ring
  · convert mul_le_mul_of_nonneg_left h₁ (by linarith [halfWidth_pos] : 0 ≤ 2*halfWidth) using 1
    ring

open ABG4.FixedR42ParentPilot ABG4.SlopeBlock32

private theorem first_eight_guards : ∀ d ∈ cells.take 8,
    d.i < 8 ∧ d.j < 8 ∧ max c0_0.cell.lo d.lo ≤ min c0_0.cell.hi d.hi := by
  decide +kernel

/-- The first eight previously accepted broad-slope leaves belong to the
first actual 128-grid parent used for entropy. -/
theorem first_eight_actual_slopes {T : Phase → ℝ}
    (hz : ∀ q, G q (T q) = 0)
    (ht : ∀ q ∈ parentCell c0_0.cell, T q ∈ Icc (q48 c0_0.cell.lo : ℝ) (q48 c0_0.cell.hi))
    (d : Proposal) (hd : d ∈ cells.take 8) {q : Phase} (hq : q ∈ d.phaseCell) :
    ((phaseU q (T q)-phaseV q (T q)/2)^2+(3/4)*phaseV q (T q)^2)/(vertical q (T q))^2 <
      (79/100 : ℝ)^2 := by
  obtain ⟨hi,hj,hover⟩ := first_eight_guards d hd
  obtain ⟨hU,hV⟩ := (slope_tile d q).1 hq
  have hparent : q ∈ parentCell c0_0.cell := by
    have hdi : d.i/8 = 0 := by omega
    have hdj : d.j/8 = 0 := by omega
    change q.1 ∈ tile (2*radius) 0 ∧ q.2 ∈ tile (2*radius) 0
    exact ⟨by simpa only [hdj] using slope_tile_subset_parent d.j hU,
      by simpa only [hdi] using slope_tile_subset_parent d.i hV⟩
  have hleaf := verified_blocks d (List.mem_of_mem_take hd)
  exact slope_on_selected_root c0_0 parent_data parent_geometry d hleaf hparent hq hover
    (ht q hparent) (hz q)

end ABG4.FixedR42ParentSlope
