module

public import Harmonic.PlanarFlux
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Localized tests for the planar entrance flux

The lower test is a positive-part power centered in an exterior ball.
Its Laplacian is nonnegative wherever the profile is nonzero, and is
bounded below in a ball concentric with the interior corkscrew. The
upper test is a smooth plateau equal to one on the observation ball.
-/

open MeasureTheory Set Metric
open scoped Laplacian ENNReal ContDiff RealInnerProductSpace

public section

namespace Harmonic

noncomputable section

/-- The chain rule for the Laplacian of a scalar function of squared Euclidean radius. -/
theorem laplacian_radialProfile {N : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (a : ℝ) (z y : Ambient N) :
    (Δ (fun x : Ambient N ↦ f (a * ‖x - z‖ ^ 2))) y =
      4 * a * (a * ‖y - z‖ ^ 2) * iteratedDeriv 2 f (a * ‖y - z‖ ^ 2) +
        2 * a * (N : ℝ) * deriv f (a * ‖y - z‖ ^ 2) := by
  let q : Ambient N → ℝ := fun x ↦ a * ‖x - z‖ ^ 2
  let A : Ambient N →L[ℝ] Ambient N →L[ℝ] ℝ := (2 * a) • innerSL ℝ
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hq (x : Ambient N) : HasFDerivAt q (A (x - z)) x := by
    have h := (((hasFDerivAt_id x).sub_const z).norm_sq).const_smul a
    change HasFDerivAt (a • fun x : Ambient N ↦ ‖x - z‖ ^ 2) (A (x - z)) x
    refine h.congr_fderiv ?_
    ext v
    have hInner (u : Ambient N) : ((innerSL ℝ) u) v = inner ℝ u v := rfl
    simp [A, two_smul, hInner]
    ring
  have hA : HasFDerivAt (fun x : Ambient N ↦ A (x - z)) A y := by
    change HasFDerivAt (A ∘ fun x : Ambient N ↦ id x - z) A y
    simpa only [ContinuousLinearMap.comp_id] using
      A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
  have hf₂ : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hf₁ := hf.differentiable (by norm_num)
  have hFirst : fderiv ℝ (f ∘ q) = (deriv f ∘ q) • fun x ↦ A (x - z) := by
    funext x
    exact ((hf₁ (q x)).hasDerivAt.comp_hasFDerivAt x (hq x)).fderiv
  have hd : HasDerivAt (deriv f) (deriv (deriv f) (q y)) (q y) :=
    (hf₂.differentiable (by norm_num) (q y)).hasDerivAt
  have hDeriv₂ := ((hd.comp_hasFDerivAt y (hq y)).smul hA).fderiv
  have hDiag (v : Ambient N) :
      iteratedFDeriv ℝ 2 (f ∘ q) y ![v, v] =
        deriv f (q y) * (2 * a) * ‖v‖ ^ 2 +
          deriv (deriv f) (q y) * (2 * a) ^ 2 * (inner ℝ (y - z) v) ^ 2 := by
    rw [iteratedFDeriv_two_apply, hFirst, hDeriv₂]
    have hSelf : ((innerSL ℝ) v) v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hInner : ((innerSL ℝ) (y - z)) v = inner ℝ (y - z) v := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, A, smul_eq_mul, hSelf, hInner]
    ring
  change (Δ (f ∘ q)) y =
    4 * a * q y * iteratedDeriv 2 f (q y) + 2 * a * (N : ℝ) * deriv f (q y)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ q) b,
    iteratedDeriv_succ, iteratedDeriv_one]
  dsimp only
  simp_rw [hDiag, b.orthonormal.norm_eq_one, one_pow, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, b.sum_sq_inner_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, q]
  ring


variable {n : ℕ}

private theorem integrable_laplacian_mul_planarFluxPotential {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z) {φ : Ambient (n + 1) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ) :
    Integrable (fun y ↦ (Δ φ) y * planarFluxPotential D y) := by
  have hΔ := continuous_laplacian_of_contDiff (hφ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))
  have hΔc := hasCompactSupport_laplacian hc
  have hU : LocallyIntegrable (planarFluxPotential D) volume :=
    locallyIntegrable_planarFluxPotential hD hUpper hLower
  simpa only [smul_eq_mul] using hU.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) hΔ hΔc

private theorem planarFluxPotential_eq_zero_of_notMem {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {y : Ambient (n + 1)} (hy : y ∉ D) :
    planarFluxPotential D y = 0 := by
  rw [planarFluxPotential, meanExitHeight_eq_of_notMem hD hy, sub_self]

private theorem planarFlux_lower_of_test {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z)
    {x : Ambient (n + 1)} {r : ℝ}
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hφ₁ : ∀ y, φ y ≤ 1) (hSupport : Function.support φ ⊆ ball x r)
    {B : Set (Ambient (n + 1))} (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤) {c : ℝ}
    (hNonneg : ∀ y, 0 ≤ (Δ φ) y * planarFluxPotential D y)
    (hPos : ∀ y ∈ B, c ≤ (Δ φ) y * planarFluxPotential D y) :
    c * volume.real B ≤ (planarEntranceMeasure hD).real (ball x r) := by
  let ν := planarEntranceMeasure hD
  obtain ⟨hFin, hFlux⟩ := planarEntranceMeasure_distributionalFlux hD hUpper hLower
  have : IsFiniteMeasureOnCompacts ν := hFin
  have hI : Integrable φ ν := hφ.continuous.integrable_of_hasCompactSupport hc
  have hJ : Integrable (fun y ↦ (Δ φ) y * planarFluxPotential D y) :=
    integrable_laplacian_mul_planarFluxPotential hD hUpper hLower hφ hc
  have hInd : Integrable ((ball x r).indicator (fun _ ↦ (1 : ℝ))) ν :=
    (integrableOn_const (measure_ball_lt_top (μ := ν)).ne).integrable_indicator measurableSet_ball
  have hcInd : Integrable (B.indicator (fun _ ↦ c)) volume :=
    (integrableOn_const hBfin).integrable_indicator hB
  calc
    c * volume.real B = ∫ y, B.indicator (fun _ ↦ c) y := by
      rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm]
    _ ≤ ∫ y, (Δ φ) y * planarFluxPotential D y := by
      apply integral_mono hcInd hJ
      intro y
      by_cases hy : y ∈ B
      · simpa only [indicator_of_mem hy] using hPos y hy
      · simpa only [indicator_of_notMem hy] using hNonneg y
    _ = ∫ y, φ y ∂ν := (hFlux hφ hc).symm
    _ ≤ ∫ y, (ball x r).indicator (fun _ ↦ (1 : ℝ)) y ∂ν := by
      apply integral_mono hI hInd
      intro y
      by_cases hy : y ∈ ball x r
      · simpa only [indicator_of_mem hy] using hφ₁ y
      · have hz : φ y = 0 := Function.notMem_support.mp (fun h ↦ hy (hSupport h))
        simp [indicator_of_notMem hy, hz]
    _ = ν.real (ball x r) := by rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]

private theorem choose_radial_exponent (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ m : ℕ, 4 ≤ m ∧ (n : ℝ) + 1 ≤ ((n : ℝ) + 2 * (m : ℝ) - 2) * (α ^ 2 / 16) := by
  have hα₂ : 0 < α ^ 2 / 16 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (((n : ℝ) + 1) / (2 * (α ^ 2 / 16)))
  refine ⟨k + 4, by omega, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (α ^ 2 / 16))).mp at hk
  have hC : (k : ℝ) * 2 ≤ (n : ℝ) + 2 * ((k + 4 : ℕ) : ℝ) - 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hk.le.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hα₂.le)

private theorem dist_corkscrew_lower {N : ℕ} {D : Set (Ambient N)}
    {z y : Ambient N} {r α : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hExterior : ball z (α * r / 8) ⊆ Dᶜ) (hy : y ∈ D) :
    α ^ 2 / 16 ≤ 4 * ‖y - z‖ ^ 2 / r ^ 2 := by
  have hDist : α * r / 8 ≤ ‖y - z‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp fun h ↦ hExterior (mem_ball.mpr h) hy
  have hSq : (α * r / 8) ^ 2 ≤ ‖y - z‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hDist _
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    α ^ 2 / 16 * r ^ 2 = 4 * (α * r / 8) ^ 2 := by ring
    _ ≤ 4 * ‖y - z‖ ^ 2 := by gcongr

private theorem dist_corkscrew_upper {N : ℕ} {x z w y : Ambient N} {r α : ℝ}
    (hα : α ≤ 1) (hr : 0 < r) (hz : z ∈ ball x (r / 8))
    (hw : w ∈ ball x (r / 8)) (hy : y ∈ ball w (α * r / 16)) :
    4 * ‖y - z‖ ^ 2 / r ^ 2 ≤ 1 / 2 := by
  have hd : ‖y - z‖ ≤ 5 * r / 16 := by
    rw [← dist_eq_norm]
    have h1 := dist_triangle y w z
    have h2 := dist_triangle w x z
    have h3 := mul_le_mul_of_nonneg_right hα hr.le
    have hz' : dist x z < r / 8 := by simpa only [dist_comm] using (mem_ball.mp hz)
    linarith [mem_ball.mp hw, mem_ball.mp hy]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  calc
    4 * ‖y - z‖ ^ 2 ≤ 4 * (5 * r / 16) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by norm_num)
    _ ≤ 1 / 2 * r ^ 2 := by nlinarith [sq_nonneg r]

private theorem volume_real_ball_mul_flux {N : ℕ} (x : Ambient N) {r : ℝ}
    (hr : 0 < r) (a : ℝ) :
    volume.real (ball x (r * a)) = r ^ N * volume.real (ball (0 : Ambient N) a) := by
  simp only [measureReal_def, Measure.addHaar_ball_mul_of_pos volume x hr,
    ENNReal.toReal_mul, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N)]

private theorem hasDerivAt_glued_le {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hv : f a = g a) (hd : f' a = g' a) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ a then f s else g s) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with ht | rfl | ht
  · rw [ite_eq_left ht.le]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact ite_eq_left (mem_Iio.mp hs).le
  · rw [ite_eq_left le_rfl]
    have hLeft : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Iic t) t :=
      (hf t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
    have hRight : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Ici t) t := by
      refine ((hg t).congr_deriv hd.symm).hasDerivWithinAt.congr ?_
        ((ite_eq_left le_rfl).trans hv)
      intro s hs
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs
      · simpa only [ite_eq_left le_rfl] using hv
      · exact ite_eq_right (not_le.mpr hs)
    have hUnion := hLeft.union hRight
    rw [Iic_union_Ici] at hUnion
    exact hasDerivWithinAt_univ.mp hUnion
  · rw [ite_eq_right (not_le.mpr ht)]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))


private def positivePartPow (m : ℕ) (t : ℝ) : ℝ := (max t 0) ^ m

private theorem positivePartPow_eq_glued {m : ℕ} (hm : 0 < m) :
    positivePartPow m = fun t ↦ if t ≤ 0 then 0 else t ^ m := by
  funext t
  by_cases ht : t ≤ 0
  · simp [positivePartPow, ht, hm.ne']
  · simp [positivePartPow, max_eq_left (le_of_not_ge ht), ht]

private theorem hasDerivAt_positivePartPow {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (positivePartPow m) ((m : ℝ) * positivePartPow (m - 1) t) t := by
  have h₀ : 0 < m := by omega
  have h₁ : 0 < m - 1 := by omega
  rw [positivePartPow_eq_glued h₀, positivePartPow_eq_glued h₁, mul_ite, mul_zero]
  exact hasDerivAt_glued_le (fun s ↦ hasDerivAt_const s 0) (hasDerivAt_pow m)
    (by simp [h₀.ne']) (by simp [h₁.ne']) t

private theorem deriv_positivePartPow {m : ℕ} (hm : 2 ≤ m) :
    deriv (positivePartPow m) = fun t ↦ (m : ℝ) * positivePartPow (m - 1) t :=
  funext fun t ↦ (hasDerivAt_positivePartPow hm t).deriv

private theorem contDiff_positivePartPow {k m : ℕ} (hm : k < m) :
    ContDiff ℝ (k : ℕ∞ω) (positivePartPow m) := by
  induction k generalizing m with
  | zero =>
    apply contDiff_zero.mpr
    change Continuous (fun t : ℝ ↦ (max t 0) ^ m)
    fun_prop
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, deriv_positivePartPow (by omega)]
    refine ⟨fun t ↦ (hasDerivAt_positivePartPow (by omega) t).differentiableAt, by simp, ?_⟩
    exact contDiff_const.mul (ih (m := m - 1) (by omega))

private theorem iteratedDeriv_two_positivePartPow {m : ℕ} (hm : 3 ≤ m) (t : ℝ) :
    iteratedDeriv 2 (positivePartPow m) t =
      (m : ℝ) * (↑(m - 1 : ℕ) : ℝ) * positivePartPow (m - 2) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_positivePartPow (by omega),
    deriv_const_mul_field, deriv_positivePartPow (by omega)]
  simp only [Nat.sub_sub, one_add_one_eq_two, mul_assoc]

private theorem radial_power_laplacian_algebra {N m : ℕ} {v r : ℝ} (hm : 4 ≤ m) :
    4 * (4 / r ^ 2) * v * ((m : ℝ) * (↑(m - 1 : ℕ) : ℝ) * (max (1 - v) 0) ^ (m - 2)) +
        2 * (4 / r ^ 2) * (N : ℝ) * (-((m : ℝ) * (max (1 - v) 0) ^ (m - 1))) =
      (8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) *
        (((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ)) := by
  by_cases hv : v ≤ 1
  · have hp : (max (1 - v) 0) ^ (m - 1) =
        (max (1 - v) 0) ^ (m - 2) * (1 - v) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ, max_eq_left (sub_nonneg.mpr hv)]
    rw [hp, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hv))]
    simp [zero_pow (show m - 2 ≠ 0 by omega), zero_pow (show m - 1 ≠ 0 by omega)]

/-- Positive-part radial test centered at an exterior corkscrew. -/
@[expose] def radialPositiveBump {N : ℕ} (m : ℕ) (z : Ambient N) (r : ℝ)
    (y : Ambient N) : ℝ :=
  (max (1 - 4 * ‖y - z‖ ^ 2 / r ^ 2) 0) ^ m

theorem radialPositiveBump_nonneg {N : ℕ} (m : ℕ) (z : Ambient N) (r : ℝ)
    (y : Ambient N) : 0 ≤ radialPositiveBump m z r y :=
  pow_nonneg (le_max_right _ _) _

theorem radialPositiveBump_le_one {N : ℕ} (m : ℕ) (z : Ambient N) (r : ℝ)
    (y : Ambient N) : radialPositiveBump m z r y ≤ 1 := by
  refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
  exact sub_le_self _ (by positivity)

theorem support_radialPositiveBump {N m : ℕ} (hm : 0 < m) (z : Ambient N) {r : ℝ}
    (hr : 0 < r) : Function.support (radialPositiveBump m z r) ⊆ ball z (r / 2) := by
  intro y hy
  by_contra hBall
  have hn : r / 2 ≤ ‖y - z‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt (fun h ↦ hBall (mem_ball.mpr h))
  have hV : 1 ≤ 4 * ‖y - z‖ ^ 2 / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    have hS := pow_le_pow_left₀ (show 0 ≤ r / 2 by positivity) hn 2
    nlinarith
  exact hy (by simp [radialPositiveBump, max_eq_right (sub_nonpos.mpr hV), hm.ne'])

theorem hasCompactSupport_radialPositiveBump {N m : ℕ} (hm : 0 < m) (z : Ambient N)
    {r : ℝ} (hr : 0 < r) : HasCompactSupport (radialPositiveBump m z r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((support_radialPositiveBump hm z hr).trans ball_subset_closedBall)

theorem contDiff_radialPositiveBump {N m : ℕ} (hm : 4 ≤ m) (z : Ambient N) (r : ℝ) :
    ContDiff ℝ 3 (radialPositiveBump m z r) := by
  change ContDiff ℝ 3 (positivePartPow m ∘ fun y : Ambient N ↦ 1 - 4 * ‖y - z‖ ^ 2 / r ^ 2)
  apply (contDiff_positivePartPow (k := 3) (by omega : 3 < m)).comp
  have hNorm : ContDiff ℝ 3 (fun y : Ambient N ↦ ‖y - z‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact contDiff_const.sub ((contDiff_const.mul hNorm).div_const _)

/-- The radial test's Laplacian on all of Euclidean space, including its support boundary. -/
theorem laplacian_radialPositiveBump {N m : ℕ} (hm : 4 ≤ m) (z y : Ambient N) (r : ℝ) :
    (Δ (radialPositiveBump m z r)) y =
      let v := 4 * ‖y - z‖ ^ 2 / r ^ 2
      (8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) *
        (((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ)) := by
  let a : ℝ := 4 / r ^ 2
  let F : ℝ → ℝ := fun t ↦ positivePartPow m (1 - t)
  have hf : ContDiff ℝ 2 F :=
    (contDiff_positivePartPow (k := 2) (by omega : 2 < m)).comp (by fun_prop)
  have ha (x : Ambient N) : a * ‖x - z‖ ^ 2 = 4 * ‖x - z‖ ^ 2 / r ^ 2 := by
    dsimp [a]
    ring
  have hF : radialPositiveBump m z r = fun x : Ambient N ↦ F (a * ‖x - z‖ ^ 2) := by
    funext x
    rw [ha x]
    rfl
  have hD (v : ℝ) : deriv F v = -((m : ℝ) * (max (1 - v) 0) ^ (m - 1)) := by
    dsimp only [F]
    rw [deriv_comp_const_sub, deriv_positivePartPow (by omega)]
    rfl
  have hD₂ (v : ℝ) : iteratedDeriv 2 F v =
      (m : ℝ) * (↑(m - 1 : ℕ) : ℝ) * (max (1 - v) 0) ^ (m - 2) := by
    dsimp only [F]
    rw [iteratedDeriv_comp_const_sub]
    simp [iteratedDeriv_two_positivePartPow (by omega : 3 ≤ m), positivePartPow]
  rw [hF, laplacian_radialProfile hf a z y, ha y, hD, hD₂]
  exact radial_power_laplacian_algebra hm

/-- Inside the support, the bracket in the explicit formula gives the sign. -/
theorem laplacian_radialPositiveBump_nonneg_iff {N m : ℕ} (hm : 4 ≤ m)
    (z y : Ambient N) {r : ℝ} (hr : 0 < r) (hv : 4 * ‖y - z‖ ^ 2 / r ^ 2 < 1) :
    0 ≤ (Δ (radialPositiveBump m z r)) y ↔
      (N : ℝ) ≤ ((N : ℝ) + 2 * (m : ℝ) - 2) * (4 * ‖y - z‖ ^ 2 / r ^ 2) := by
  have hm₀ : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < max (1 - 4 * ‖y - z‖ ^ 2 / r ^ 2) 0 :=
    (sub_pos.mpr hv).trans_le (le_max_left _ _)
  rw [laplacian_radialPositiveBump hm]
  exact (mul_nonneg_iff_of_pos_left (by positivity)).trans sub_nonneg

/-- At and outside the support boundary, the Laplacian vanishes. -/
theorem laplacian_radialPositiveBump_eq_zero_of {N m : ℕ} (hm : 4 ≤ m)
    (z y : Ambient N) (r : ℝ) (hv : 1 ≤ 4 * ‖y - z‖ ^ 2 / r ^ 2) :
    (Δ (radialPositiveBump m z r)) y = 0 := by
  rw [laplacian_radialPositiveBump hm]
  simp [max_eq_right (sub_nonpos.mpr hv), zero_pow (show m - 2 ≠ 0 by omega)]

/-- A uniform second-derivative scale bound for the radial test. -/
theorem laplacian_radialPositiveBump_abs_le {N m : ℕ} (hm : 4 ≤ m)
    (z y : Ambient N) {r : ℝ} (hr : 0 < r) :
    |(Δ (radialPositiveBump m z r)) y| ≤ 8 * (m : ℝ) * ((N : ℝ) + 2 * (m : ℝ)) / r ^ 2 := by
  let v := 4 * ‖y - z‖ ^ 2 / r ^ 2
  by_cases hv : v < 1
  · have hv₀ : 0 ≤ v := by dsimp [v]; positivity
    have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN₀ : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hCoef : 0 ≤ (N : ℝ) + 2 * (m : ℝ) - 2 := by linarith
    have hB : |((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ)| ≤ (N : ℝ) + 2 * (m : ℝ) := by
      rw [abs_le]
      have hLo := mul_nonneg hCoef hv₀
      have hHi := mul_le_mul_of_nonneg_left hv.le hCoef
      rw [mul_one] at hHi
      constructor <;> linarith
    have hPow : (max (1 - v) 0) ^ (m - 2) ≤ 1 :=
      pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
    rw [laplacian_radialPositiveBump hm]
    change |(8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) *
      (((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ))| ≤ _
    have hA : 0 ≤ (8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) := by positivity
    rw [abs_mul, abs_of_nonneg hA]
    calc
      _ ≤ (8 * (m : ℝ) / r ^ 2) * 1 * ((N : ℝ) + 2 * (m : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hB (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [laplacian_radialPositiveBump_eq_zero_of hm z y r (not_lt.mp hv), abs_zero]
    positivity

private theorem radial_laplace_bracket {N m : ℕ} {α v : ℝ} (hm : 4 ≤ m)
    (hExponent : (N : ℝ) + 1 ≤ ((N : ℝ) + 2 * (m : ℝ) - 2) * (α ^ 2 / 16))
    (hv : α ^ 2 / 16 ≤ v) : 1 ≤ ((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ) := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hCoeff : 0 ≤ (N : ℝ) + 2 * (m : ℝ) - 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hMult := mul_le_mul_of_nonneg_left hv hCoeff
  linarith

private theorem radial_laplace_lower_in_band {N m : ℕ} {r v : ℝ} (hr : 0 < r)
    (hLower : 1 ≤ ((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ)) (hUpper : v ≤ 1 / 2) :
    8 * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 2) / r ^ 2 ≤
      (8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) *
        (((N : ℝ) + 2 * (m : ℝ) - 2) * v - (N : ℝ)) := by
  have hHalf : (1 / 2 : ℝ) ≤ max (1 - v) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  calc
    _ = (8 * (m : ℝ) / r ^ 2) * (1 / 2 : ℝ) ^ (m - 2) * 1 := by ring
    _ ≤ _ := by
      have hM : 0 ≤ 8 * (m : ℝ) / r ^ 2 := by positivity
      have hP : (1 / 2 : ℝ) ^ (m - 2) ≤ (max (1 - v) 0) ^ (m - 2) :=
        pow_le_pow_left₀ (by norm_num) hHalf _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hP hM) hLower (by norm_num) (by positivity)

private theorem planarFlux_lower_of_radial_test {m : ℕ} (hm : 4 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hExponent : ((n + 1 : ℕ) : ℝ) + 1 ≤
      (((n + 1 : ℕ) : ℝ) + 2 * (m : ℝ) - 2) * (α ^ 2 / 16))
    {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (hProfile : ∀ y ∈ D, 0 ≤ planarFluxPotential D y)
    {r : ℝ} (hr : 0 < r) {x z w : Ambient (n + 1)}
    (hz : z ∈ ball x (r / 8)) (hw : w ∈ ball x (r / 8))
    (hExterior : ball z (α * r / 8) ⊆ Dᶜ)
    (hInterior : ball w (α * r / 8) ⊆ D)
    {L : ℝ} (hL : 0 ≤ L)
    (hLocal : ∀ y ∈ ball w (α * r / 16), L ≤ planarFluxPotential D y)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ)
    (hφ₁ : ∀ y, φ y ≤ 1) (hφs : Function.support φ ⊆ ball z (r / 2))
    (hLap : ∀ y, (Δ φ) y =
      let v := 4 * ‖y - z‖ ^ 2 / r ^ 2
      (8 * (m : ℝ) / r ^ 2) * (max (1 - v) 0) ^ (m - 2) *
        ((((n + 1 : ℕ) : ℝ) + 2 * (m : ℝ) - 2) * v - ((n + 1 : ℕ) : ℝ))) :
    (8 * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 2) *
      volume.real (ball (0 : Ambient (n + 1)) (α / 16))) *
        (r ^ (n + 1) / r ^ 2) * L ≤ (planarEntranceMeasure hD).real (ball x r) := by
  let B := ball w (α * r / 16)
  let b : ℝ := 8 * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 2) / r ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hSub : Function.support φ ⊆ ball x r := by
    intro y hy
    apply mem_ball.mpr
    linarith [dist_triangle y z x, mem_ball.mp (hφs hy), mem_ball.mp hz]
  have hInside : B ⊆ D := by
    intro y hy
    apply hInterior
    apply mem_ball.mpr
    have hrad : 0 ≤ α * r := by positivity
    linarith [mem_ball.mp hy]
  have hLmin (y : Ambient (n + 1)) (hy : y ∈ D) :=
    radial_laplace_bracket hm hExponent (dist_corkscrew_lower hα hr hExterior hy)
  have hNonneg (y : Ambient (n + 1)) : 0 ≤ (Δ φ) y * planarFluxPotential D y := by
    by_cases hy : y ∈ D
    · have hDelta : 0 ≤ (Δ φ) y := by
        rw [hLap y]
        exact mul_nonneg (by positivity) (zero_le_one.trans (hLmin y hy))
      exact mul_nonneg hDelta (hProfile y hy)
    · rw [planarFluxPotential_eq_zero_of_notMem hD hy, mul_zero]
  have hPos (y : Ambient (n + 1)) (hy : y ∈ B) : b * L ≤ (Δ φ) y * planarFluxPotential D y := by
    have hDelta : b ≤ (Δ φ) y := by
      rw [hLap y]
      exact radial_laplace_lower_in_band hr (hLmin y (hInside hy))
        (dist_corkscrew_upper hα₁ hr hz hw hy)
    exact mul_le_mul hDelta (hLocal y hy) hL (hb.trans hDelta)
  have hMass := planarFlux_lower_of_test hD hUpper hLower hφ hφc hφ₁ hSub
    (B := B) (by exact measurableSet_ball) (by exact measure_ball_lt_top.ne) hNonneg hPos
  refine le_trans ?_ hMass
  have hVol : volume.real B =
      r ^ (n + 1) * volume.real (ball (0 : Ambient (n + 1)) (α / 16)) := by
    dsimp [B]
    rw [show α * r / 16 = r * (α / 16) by ring, volume_real_ball_mul_flux w hr]
  rw [hVol]
  exact le_of_eq (by dsimp [b]; ring)

/-- A lower flux estimate from two corkscrews and a uniform lower profile value on
the inner half of the interior corkscrew ball. -/
theorem planarFlux_lower_of_corkscrew_profile {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient (n + 1))} (hD : IsOpen D)
      (_hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
      (_hLower : ∀ y ∈ D, -H ≤ planarHeight y)
      (_hProfile : ∀ y ∈ D, 0 ≤ planarFluxPotential D y)
      {r : ℝ} (_hr : 0 < r) {x z w : Ambient (n + 1)},
      z ∈ ball x (r / 8) → w ∈ ball x (r / 8) →
        ball z (α * r / 8) ⊆ Dᶜ → ball w (α * r / 8) ⊆ D →
        ∀ {L : ℝ}, 0 ≤ L →
          (∀ y ∈ ball w (α * r / 16), L ≤ planarFluxPotential D y) →
          C * (r ^ (n + 1) / r ^ 2) * L ≤ (planarEntranceMeasure hD).real (ball x r) := by
  obtain ⟨m, hm, hExp⟩ := choose_radial_exponent (n + 1) hα
  have hVol : 0 < volume.real (ball (0 : Ambient (n + 1)) (α / 16)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have hmPos : 0 < m := by omega
  refine ⟨8 * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 2) *
    volume.real (ball (0 : Ambient (n + 1)) (α / 16)), by positivity, ?_⟩
  intro D hD hUpper H hLower hProfile r hr x z w hz hw hExterior hInterior L hL hLocal
  exact planarFlux_lower_of_radial_test hm hα hα₁ hExp hD hUpper hLower hProfile hr hz hw
    hExterior hInterior hL hLocal (contDiff_radialPositiveBump hm z r)
    (hasCompactSupport_radialPositiveBump hmPos z hr) (radialPositiveBump_le_one m z r)
    (support_radialPositiveBump hmPos z hr) (fun y ↦ laplacian_radialPositiveBump hm z y r)

private theorem planarFlux_upper_of_test {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z)
    {x : Ambient (n + 1)} {r : ℝ} (hr : 0 < r)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (hφ₀ : ∀ y, 0 ≤ φ y) (hφ₁ : ∀ y ∈ ball x r, 1 ≤ φ y)
    (hSupport : Function.support (Δ φ) ⊆ ball x (2 * r))
    {K M : ℝ} (hK : 0 ≤ K)
    (hDeriv : ∀ y ∈ ball x (2 * r), |(Δ φ) y| ≤ K / r ^ 2)
    (hProfile : ∀ y ∈ ball x (2 * r), |planarFluxPotential D y| ≤ M) :
    (planarEntranceMeasure hD).real (ball x r) ≤
      (K * volume.real (ball (0 : Ambient (n + 1)) 2)) * (r ^ (n + 1) / r ^ 2) * M := by
  let ν := planarEntranceMeasure hD
  obtain ⟨hFin, hFlux⟩ := planarEntranceMeasure_distributionalFlux hD hUpper hLower
  have : IsFiniteMeasureOnCompacts ν := hFin
  have hI : Integrable φ ν := hφ.continuous.integrable_of_hasCompactSupport hc
  have hJ : Integrable (fun y ↦ (Δ φ) y * planarFluxPotential D y) :=
    integrable_laplacian_mul_planarFluxPotential hD hUpper hLower hφ hc
  have hInd : Integrable ((ball x r).indicator (fun _ ↦ (1 : ℝ))) ν :=
    (integrableOn_const (measure_ball_lt_top (μ := ν)).ne).integrable_indicator measurableSet_ball
  let b := K / r ^ 2 * M
  have hMaj : Integrable ((ball x (2 * r)).indicator (fun _ ↦ b)) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  calc
    ν.real (ball x r) = ∫ y, (ball x r).indicator (fun _ ↦ (1 : ℝ)) y ∂ν := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one]
    _ ≤ ∫ y, φ y ∂ν := by
      apply integral_mono hInd hI
      intro y
      by_cases hy : y ∈ ball x r
      · simpa only [indicator_of_mem hy] using hφ₁ y hy
      · simpa only [indicator_of_notMem hy] using hφ₀ y
    _ = ∫ y, (Δ φ) y * planarFluxPotential D y := hFlux hφ hc
    _ ≤ ∫ y, (ball x (2 * r)).indicator (fun _ ↦ b) y := by
      apply integral_mono hJ hMaj
      intro y
      by_cases hy : y ∈ ball x (2 * r)
      · rw [indicator_of_mem hy]
        calc
          _ ≤ |(Δ φ) y * planarFluxPotential D y| := le_abs_self _
          _ = |(Δ φ) y| * |planarFluxPotential D y| := abs_mul _ _
          _ ≤ b := mul_le_mul (hDeriv y hy) (hProfile y hy) (abs_nonneg _)
            (div_nonneg hK (sq_nonneg r))
      · have hz : (Δ φ) y = 0 := Function.notMem_support.mp (fun h ↦ hy (hSupport h))
        simp [indicator_of_notMem hy, hz]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul,
        mul_comm 2 r, volume_real_ball_mul_flux x hr]
      dsimp [b]
      ring

/-- The upper flux cutoff, equal to one up to radius `r` and zero at radius `2*r`. -/
@[expose] def radialUpperBump {n : ℕ} (x : Ambient n) (r : ℝ) (y : Ambient n) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - inner ℝ (y - x) (y - x)) / (3 * r ^ 2))

/-- The fixed scalar profile whose dilation gives `radialUpperBump`. -/
private def radialUpperProfile (v : ℝ) : ℝ :=
  Real.smoothTransition ((4 - v) / 3)

private theorem radialUpperProfile_contDiff : ContDiff ℝ 3 radialUpperProfile := by
  unfold radialUpperProfile
  apply Real.smoothTransition.contDiff.comp
  fun_prop

private theorem radialUpperBump_eq_profile {n : ℕ} {x y : Ambient n} {r : ℝ} (hr : r ≠ 0) :
    radialUpperBump x r y = radialUpperProfile (‖y - x‖ ^ 2 / r ^ 2) := by
  unfold radialUpperBump radialUpperProfile
  rw [real_inner_self_eq_norm_sq]
  field_simp

/-- A dimension-dependent bound for the scalar expression in the radial Laplacian formula
on the only interval used by the cutoff, namely `0 ≤ v ≤ 4`. -/
private theorem exists_radialUpperProfile_laplacian_bound (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 0 ≤ v → v ≤ 4 →
      |4 * v * iteratedDeriv 2 radialUpperProfile v + 2 * (N : ℝ) * deriv radialUpperProfile v|
        ≤ K := by
  let q : ℝ → ℝ := fun v ↦
    |4 * v * iteratedDeriv 2 radialUpperProfile v + 2 * (N : ℝ) * deriv radialUpperProfile v|
  have hq : Continuous q := by
    dsimp [q]
    have h₂ : Continuous (iteratedDeriv 2 radialUpperProfile) :=
      radialUpperProfile_contDiff.continuous_iteratedDeriv 2 (by norm_num)
    have h₁ : Continuous (deriv radialUpperProfile) :=
      radialUpperProfile_contDiff.continuous_deriv (by norm_num)
    exact (((continuous_const.mul continuous_id).mul h₂).add
      (continuous_const.mul h₁)).abs
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 4)).bddAbove_image hq.continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun v hv₀ hv₄ ↦ ?_⟩
  exact (hK ⟨v, ⟨hv₀, hv₄⟩, rfl⟩).trans (le_max_right _ _)

theorem radialUpperBump_nonneg {n : ℕ} (x : Ambient n) (r : ℝ) (y : Ambient n) :
    0 ≤ radialUpperBump x r y := Real.smoothTransition.nonneg _

theorem radialUpperBump_le_one {n : ℕ} (x : Ambient n) (r : ℝ) (y : Ambient n) :
    radialUpperBump x r y ≤ 1 := Real.smoothTransition.le_one _

theorem radialUpperBump_eq_one_of_norm_le {n : ℕ} {x y : Ambient n} {r : ℝ}
    (hr : 0 < r) (hxy : ‖y - x‖ ≤ r) : radialUpperBump x r y = 1 := by
  unfold radialUpperBump
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖y - x‖ ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_nonneg (‖y - x‖ - r), norm_nonneg (y - x)]
  rw [real_inner_self_eq_norm_sq]
  have hden : 0 < 3 * r ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

theorem radialUpperBump_eq_zero_of_two_mul_le {n : ℕ} {x y : Ambient n} {r : ℝ}
    (hr : 0 ≤ r) (hxy : 2 * r ≤ ‖y - x‖) : radialUpperBump x r y = 0 := by
  unfold radialUpperBump
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 * r ^ 2 ≤ ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg (‖y - x‖ - 2 * r)]
  rw [real_inner_self_eq_norm_sq]
  by_cases hz : r = 0
  · simp [hz]
  · have hpos : 0 < 3 * r ^ 2 := by positivity
    exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, le_of_lt hpos⟩)

theorem radialUpperBump_contDiff {n : ℕ} (x : Ambient n) (r : ℝ) :
    ContDiff ℝ 3 (radialUpperBump x r) := by
  unfold radialUpperBump
  by_cases hr : r = 0
  · simpa [hr] using (contDiff_const : ContDiff ℝ 3 (fun _ : Ambient n => (0 : ℝ)))
  apply Real.smoothTransition.contDiff.comp
  have hsub : ContDiff ℝ 3 (fun y : Ambient n => y - x) :=
    contDiff_id.sub contDiff_const
  have hinner : ContDiff ℝ 3 (fun y : Ambient n => inner ℝ (y - x) (y - x)) :=
    hsub.inner ℝ hsub
  apply (contDiff_const.sub hinner).div contDiff_const
  intro y
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)

theorem radialUpperBump_hasCompactSupport {n : ℕ} (x : Ambient n) {r : ℝ} (hr : 0 ≤ r) :
    HasCompactSupport (radialUpperBump x r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2 * r))
  intro y hy
  rw [Metric.mem_closedBall]
  by_contra h
  have hfar : 2 * r < ‖y - x‖ := lt_of_not_ge h
  have hzero := radialUpperBump_eq_zero_of_two_mul_le (x := x) hr hfar.le
  exact hy hzero

private theorem deriv_eq_zero_on_Ici {f : ℝ → ℝ} {a : ℝ}
    (hd : Differentiable ℝ f) (hz : ∀ t ≥ a, f t = 0) {t : ℝ} (ht : a ≤ t) :
    deriv f t = 0 := by
  have hUnique := uniqueDiffOn_Ici a t (mem_Ici.mpr ht)
  have hg : HasDerivWithinAt f 0 (Ici a) t :=
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun u hu ↦ hz u (mem_Ici.mp hu)) (hz t ht)
  rw [← (hd t).derivWithin hUnique, hg.derivWithin hUnique]

private theorem radialUpperProfile_deriv_zero {v : ℝ} (hv : 4 ≤ v) :
    deriv radialUpperProfile v = 0 :=
  deriv_eq_zero_on_Ici (radialUpperProfile_contDiff.differentiable (by norm_num))
    (fun t ht ↦ Real.smoothTransition.zero_of_nonpos (show (4 - t) / 3 ≤ 0 by linarith)) hv

private theorem radialUpperProfile_second_deriv_zero {v : ℝ} (hv : 4 ≤ v) :
    iteratedDeriv 2 radialUpperProfile v = 0 := by
  have hd : ContDiff ℝ 1 (deriv radialUpperProfile) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) radialUpperProfile from
      radialUpperProfile_contDiff.of_le (by norm_num))).2.2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_eq_zero_on_Ici (hd.differentiable (by norm_num))
    (fun _ ht ↦ radialUpperProfile_deriv_zero ht) hv

private theorem laplacian_radialUpperBump_formula {N : ℕ} (x y : Ambient N) {r : ℝ} (hr : 0 < r) :
    (Δ (radialUpperBump x r)) y =
      let v := ‖y - x‖ ^ 2 / r ^ 2
      (4 * v * iteratedDeriv 2 radialUpperProfile v +
        2 * (N : ℝ) * deriv radialUpperProfile v) / r ^ 2 := by
  let a : ℝ := (r ^ 2)⁻¹
  have harg (u : Ambient N) : a * ‖u - x‖ ^ 2 = ‖u - x‖ ^ 2 / r ^ 2 := by
    dsimp [a]
    rw [div_eq_mul_inv, mul_comm]
  have hrewrite : radialUpperBump x r =
      fun u : Ambient N ↦ radialUpperProfile (a * ‖u - x‖ ^ 2) := by
    funext u
    exact (radialUpperBump_eq_profile hr.ne').trans (congrArg radialUpperProfile (harg u).symm)
  rw [hrewrite, laplacian_radialProfile
    (radialUpperProfile_contDiff.of_le (by norm_num)), harg y]
  dsimp [a]
  ring

/-- The upper test's Laplacian is zero even at the outer support sphere. -/
theorem radialUpperBump_laplacian_support {N : ℕ} (x : Ambient N) {r : ℝ} (hr : 0 < r) :
    Function.support (Δ (radialUpperBump x r)) ⊆ ball x (2 * r) := by
  intro y hy
  by_contra hy'
  have hn : 2 * r ≤ ‖y - x‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt (fun h ↦ hy' (mem_ball.mpr h))
  have hv : 4 ≤ ‖y - x‖ ^ 2 / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have h := pow_le_pow_left₀ (show 0 ≤ 2 * r by positivity) hn 2
    nlinarith
  apply hy
  rw [laplacian_radialUpperBump_formula x y hr]
  simp only [radialUpperProfile_deriv_zero hv, radialUpperProfile_second_deriv_zero hv,
    mul_zero, add_zero, zero_div]

/-- A uniform bound on the Laplacian of the upper cutoff after rescaling. -/
theorem exists_radialUpperBump_laplacian_bound (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x y : Ambient N) (r : ℝ), 0 < r →
      |(Δ (radialUpperBump x r)) y| ≤ K / r ^ 2 := by
  obtain ⟨K, hK₀, hK⟩ := exists_radialUpperProfile_laplacian_bound N
  refine ⟨K, hK₀, fun x y r hr ↦ ?_⟩
  by_cases hy : y ∈ ball x (2 * r)
  · have hv₀ : 0 ≤ ‖y - x‖ ^ 2 / r ^ 2 := by positivity
    have hv₄ : ‖y - x‖ ^ 2 / r ^ 2 ≤ 4 := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      have hn : ‖y - x‖ ≤ 2 * r := by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
      have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith
    rw [laplacian_radialUpperBump_formula x y hr, abs_div, abs_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right (hK _ hv₀ hv₄) (sq_nonneg r)
  · have hz : (Δ (radialUpperBump x r)) y = 0 :=
      Function.notMem_support.mp (fun h ↦ hy (radialUpperBump_laplacian_support x hr h))
    rw [hz, abs_zero]
    positivity

/-- A local upper flux estimate from a uniform bound on the profile on the double ball. -/
theorem planarFlux_upper_of_profile (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient (n + 1))} (hD : IsOpen D)
      (_hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
      (_hLower : ∀ y ∈ D, -H ≤ planarHeight y)
      (x : Ambient (n + 1)) {r : ℝ} (_hr : 0 < r) {M : ℝ},
      (∀ y ∈ ball x (2 * r), |planarFluxPotential D y| ≤ M) →
        (planarEntranceMeasure hD).real (ball x r) ≤ C * (r ^ (n + 1) / r ^ 2) * M := by
  obtain ⟨K, hK₀, hK⟩ := exists_radialUpperBump_laplacian_bound (n + 1)
  have hVol : 0 < volume.real (ball (0 : Ambient (n + 1)) 2) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  refine ⟨(K + 1) * volume.real (ball (0 : Ambient (n + 1)) 2), by positivity, ?_⟩
  intro D hD hUpper H hLower x r hr M hLocal
  exact planarFlux_upper_of_test hD hUpper hLower hr
    (radialUpperBump_contDiff x r) (radialUpperBump_hasCompactSupport x hr.le)
    (radialUpperBump_nonneg x r)
    (fun y hy ↦ ge_of_eq (radialUpperBump_eq_one_of_norm_le hr
      (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)))
    (radialUpperBump_laplacian_support x hr) (K := K + 1) (by positivity)
    (fun y _ ↦ (hK x y r hr).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)))
    hLocal

end

end Harmonic
