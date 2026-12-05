module

public import ABG4.RellichCapGeometry
public import ABG4.RellichWeakCapProfile
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Uniqueness of one-sided derivatives on a Lipschitz graph cap

A capped convex epigraph contained in the physical cap has the same bottom
point over the interior of the horizontal square.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open ABG4.PhysicalStage
open scoped NNReal

noncomputable section

/-- One-sided derivatives are unique at every bottom point over the open
horizontal square with a positive vertical gap to the top. -/
theorem uniqueDiffWithinAt_rellichGraphCap {H : Phase → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K H) {L M : ℝ} {p : Phase}
    (hp : p ∈ Ioo 0 L ×ˢ Ioo 0 L) (hGap : H p < M) :
    UniqueDiffWithinAt ℝ (rellichGraphCap H L M) (p, H p) := by
  let E (q : Phase) : ℝ := H p + (K : ℝ) * dist q p
  let C := rellichGraphCap E L M
  have hE₀ : E p = H p := by simp [E]
  have hE : Continuous E :=
    continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))
  have hSq : Convex ℝ (rellichSquare L) := by
    rw [rellichSquare, Icc_prod_eq]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hEC : ConvexOn ℝ (rellichSquare L) E := by
    have h := ((convexOn_dist p hSq).smul K.coe_nonneg).add_const (H p)
    rw [show E = ((fun q ↦ (K : ℝ) • dist q p) + fun _ ↦ H p) by
      funext q
      change H p + (K : ℝ) * dist q p = (K : ℝ) * dist q p + H p
      exact add_comm _ _]
    exact h
  have hMC : Convex ℝ {w : Phase × ℝ | w.2 ≤ M} :=
    (convex_Iic M).linear_preimage (LinearMap.snd ℝ Phase ℝ)
  have hC : Convex ℝ C := by
    have hEq : C = {w | w.1 ∈ rellichSquare L ∧ E w.1 ≤ w.2} ∩ {w | w.2 ≤ M} := by
      ext w
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
      exact and_assoc.symm
    rw [hEq]
    exact hEC.convex_epigraph.inter hMC
  have hInt : (interior C).Nonempty := by
    have hPoint : (p, (H p + M) / 2) ∈ rellichOpenCap E L M := by
      refine ⟨hp, ?_, ?_⟩
      · change E p < (H p + M) / 2
        rw [hE₀]
        linarith
      · change (H p + M) / 2 < M
        linarith
    exact ⟨_, interior_maximal (rellichOpenCap_subset E L M) (isOpen_rellichOpenCap hE L M) hPoint⟩
  have hSub : C ⊆ rellichGraphCap H L M := by
    intro w hw
    have hBound : H w.1 ≤ E w.1 := by
      have hs := (le_abs_self (H w.1 - H p)).trans
        (by simpa only [Real.dist_eq] using hLip.dist_le_mul w.1 p)
      dsimp only [E]
      linarith
    exact ⟨hw.1, hBound.trans hw.2.1, hw.2.2⟩
  have hpC : (p, H p) ∈ C := by
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hp
    exact ⟨⟨⟨hx.le, hy.le⟩, ⟨hx'.le, hy'.le⟩⟩, hE₀.le, hGap.le⟩
  exact (uniqueDiffWithinAt_convex hC hInt (subset_closure hpC)).mono hSub

/-- The horizontal boundary of the square is negligible for the projected
measure, so the single-point uniqueness theorem holds almost everywhere. -/
theorem ae_uniqueDiffWithinAt_rellichGraphCap {H : Phase → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K H) {L M : ℝ}
    (hGap : ∀ p ∈ rellichSquare L, H p < M) :
    ∀ᵐ p ∂(volume : Measure Phase).restrict (rellichSquare L),
      UniqueDiffWithinAt ℝ (rellichGraphCap H L M) (p, H p) := by
  have hBase : Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L =ᵐ[(volume : Measure Phase)] rellichSquare L := by
    rw [Measure.volume_eq_prod, rellichSquare, Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hMem : ∀ᵐ p ∂(volume : Measure Phase).restrict (rellichSquare L), p ∈ rellichSquare L :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [ae_restrict_of_ae hBase, hMem] with p hp hps
  exact uniqueDiffWithinAt_rellichGraphCap hLip (hp.mpr hps) (hGap p hps)

/-- The projected trace window of a physical profile with positive top height
has unique one-sided derivatives almost everywhere. -/
theorem ae_uniqueDiffWithinAt_capProfile_traceWindow (P : CapProfile) {K : ℝ≥0}
    (hLip : LipschitzWith K P.height) {L M : ℝ} (hM : 0 < M)
    (ψ : Phase × ℝ → ℝ) :
    let H := P.height ∘ rellichHorizontalPoint
    ∀ᵐ p ∂(volume : Measure Phase).restrict (rellichTraceWindow H L ψ),
      UniqueDiffWithinAt ℝ (rellichGraphCap H L M) (p, H p) := by
  intro H
  have hHLip : LipschitzWith (K * ‖rellichHorizontalPoint‖₊) H :=
    hLip.comp rellichHorizontalPoint.lipschitzWith
  have hGap (p : Phase) : H p < M := (P.height_nonpos (rellichHorizontalPoint p)).trans_lt hM
  exact ae_restrict_of_ae_restrict_of_subset (fun _ hp ↦ hp.2)
    (ae_uniqueDiffWithinAt_rellichGraphCap hHLip (fun p _ ↦ hGap p))

#print axioms uniqueDiffWithinAt_rellichGraphCap
#print axioms ae_uniqueDiffWithinAt_rellichGraphCap
#print axioms ae_uniqueDiffWithinAt_capProfile_traceWindow

end

end ABG4.Periodic
