module

public import ABG4.FixedR42ParentMirror

@[expose] public section
namespace ABG4.FixedR42Parent

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.ModalPartialJet
  ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.RowReplay Set

noncomputable section

/-- Point on the source half used by a reconstructed parent tile. -/
def foldedPhase (i : ℕ) (q : Phase) : Phase := if i < 64 then q else mirrorPhase q

/-- The authentic broad-leaf bound applies to the folded selected root, including
in the reflected half. The broad leaf itself must have a checked `Result`. -/
theorem folded_slope_of_verified_leaf (c : ℕ → ℕ → Candidate)
    (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (hidx : ∀ i < 64, ∀ j < 128, (c i j).cell.i = i ∧ (c i j).cell.j = j)
    (hcheck : ∀ i < 64, ∀ j < 128, CheckedCell (c i j) (W i j))
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0) (hMirror : ∀ q, T (mirrorPhase q) = T q)
    {i j : ℕ} (hi : i < 128) (hj : j < 128) {q : Phase} (hq : q ∈ parentTile i j)
    (ht : let p := foldedCandidate c i j
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi))
    (d : Proposal) {D : ℚ} (hl : ABG4.SlopeBlockReplay.Result d D)
    (hLeaf : foldedPhase i q ∈ d.phaseCell)
    (hOverlap : let p := foldedCandidate c i j
      max p.cell.lo d.lo ≤ min p.cell.hi d.hi) :
    ((phaseU q (T q)-phaseV q (T q)/2)^2+(3/4)*phaseV q (T q)^2)/(vertical q (T q))^2 <
      (79/100 : ℝ)^2 := by
  let r := foldParentRow i j
  have hr := foldParentRow_bounds hi hj
  have hC : foldedPhase i q ∈ parentCell (c r.1 r.2).cell := by
    have hEq := hidx _ hr.1 _ hr.2
    change (foldedPhase i q).1 ∈ tile (2*radius) (c r.1 r.2).cell.j ∧
      (foldedPhase i q).2 ∈ tile (2*radius) (c r.1 r.2).cell.i
    rw [hEq.1,hEq.2]
    by_cases h : i < 64
    · simpa only [r,foldParentRow,foldedPhase,ite_eq_left h, parentTile, Set.mem_setOf_eq] using hq
    · simp only [foldParentRow,foldedPhase,ite_eq_right h]
      exact ⟨mirror_mem_parent_tile hj hq.1,mirror_mem_parent_tile hi hq.2⟩
  have he : T (foldedPhase i q) = T q := by
    unfold foldedPhase
    split
    · rfl
    · exact hMirror q
  have hb := (hcheck _ hr.1 _ hr.2).slope_bound d hl hC hLeaf hOverlap ht (by rw [← he]; exact hz _)
  by_cases h : i < 64
  · simpa only [foldedPhase, ite_eq_left h] using hb
  · simpa only [foldedPhase, ite_eq_right h, hMirror, slopeSq_mirrorPhase] using hb

#print axioms folded_slope_of_verified_leaf

end

end ABG4.FixedR42Parent
