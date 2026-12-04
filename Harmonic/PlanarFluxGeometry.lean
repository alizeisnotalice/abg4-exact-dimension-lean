module

public import Harmonic.DynkinStopping
public import Harmonic.NestedExit
public import Harmonic.PlaneEntrance
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic

/-!
# Exit coordinates of planar entrance domains

A lower bound on the domain's normal coordinate guarantees finite Brownian exit.
If the domain contains the upper half-space, it also gives explicit bounds on
the exit height, including the time-zero convention for exterior poles.
These bounds yield local integrability of the mean exit height.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Harmonic

noncomputable section

variable {n : ℕ} {D : Set (Ambient (n + 1))} {H : ℝ}

/-- The normal coordinate for the entrance hyperplane. -/
def planarHeight (z : Ambient (n + 1)) : ℝ := z.ofLp (Fin.last n)

theorem continuous_planarHeight : Continuous (planarHeight (n := n)) :=
  PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)

theorem planar_ae_finiteExit (z : Ambient (n + 1))
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) :
    ∀ᵐ w ∂euclideanWiener (n + 1) z, exitTime D w ≠ ⊤ :=
  euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower

private theorem exitTime_zero_of_start_outside {m : ℕ} {U : Set (Ambient m)}
    (hU : IsOpen U) {w : Path (Ambient m)} (hw : w 0 ∉ U) : exitTime U w = 0 :=
  le_antisymm ((exitTime_le_iff_exists hU w 0).2 ⟨0, le_rfl, hw⟩) bot_le

theorem ae_exitPoint_eq_of_notMem {m : ℕ} {U : Set (Ambient m)}
    (hU : IsOpen U) {z : Ambient m} (hz : z ∉ U) :
    ∀ᵐ w ∂euclideanWiener m z, exitPoint U w = z := by
  filter_upwards [euclideanWiener_ae_start z] with w hw
  simpa [exitPoint, exitTime_zero_of_start_outside hU (hw ▸ hz)] using hw

theorem ae_boundedExitTime_zero_of_notMem {m : ℕ} {U : Set (Ambient m)}
    (hU : IsOpen U) {z : Ambient m} (hz : z ∉ U) (T : Time) :
    ∀ᵐ w ∂euclideanWiener m z, boundedExitTime U T w = 0 := by
  filter_upwards [euclideanWiener_ae_start z] with w hw
  simp [boundedExitTime, exitTime_zero_of_start_outside hU (hw ▸ hz)]

private theorem planarHeight_lower_of_mem_closure
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {x : Ambient (n + 1)}
    (hx : x ∈ closure D) : -H ≤ planarHeight x :=
  closure_minimal (fun x hx ↦ hLower x hx) (isClosed_Ici.preimage continuous_planarHeight) hx

theorem planar_ae_exitHeight_bounds (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (z : Ambient (n + 1)) :
    ∀ᵐ w ∂euclideanWiener (n + 1) z,
      min (-H) (planarHeight z) ≤ planarHeight (exitPoint D w) ∧
        planarHeight (exitPoint D w) ≤ 0 := by
  by_cases hz : z ∈ D
  · filter_upwards [euclideanWiener_ae_start z, planar_ae_finiteExit z hLower] with w hw hf
    have hFront := exitPoint_mem_frontier hD (hw ▸ hz) hf
    rw [frontier, hD.interior_eq] at hFront
    exact ⟨(min_le_left _ _).trans (planarHeight_lower_of_mem_closure hLower hFront.1),
      le_of_not_gt (fun hpos ↦ hFront.2 (hUpper hpos))⟩
  · filter_upwards [ae_exitPoint_eq_of_notMem hD hz] with w hw
    rw [hw]
    exact ⟨min_le_right _ _, le_of_not_gt (fun hpos ↦ hz (hUpper hpos))⟩

theorem planar_ae_stoppedHeight_lower_all (hD : IsOpen D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {z : Ambient (n + 1)} (hz : z ∈ D) :
    ∀ᵐ w ∂euclideanWiener (n + 1) z, ∀ T : Time,
      -H ≤ planarHeight (w (boundedExitTime D T w)) := by
  filter_upwards [euclideanWiener_ae_start z] with w hw
  intro T
  by_cases ht : exitTime D w ≤ (T : ℝ≥0∞)
  · have hFinite := ne_of_lt (ht.trans_lt ENNReal.coe_lt_top)
    have hFront := exitPoint_mem_frontier hD (hw ▸ hz) hFinite
    rw [frontier, hD.interior_eq] at hFront
    simpa only [boundedExitTime, min_eq_left ht, exitPoint] using
      planarHeight_lower_of_mem_closure hLower hFront.1
  · have hInside : w T ∈ D := by
      by_contra hOutside
      exact ht ((exitTime_le_iff_exists hD w T).2 ⟨T, le_rfl, hOutside⟩)
    simpa [boundedExitTime, min_eq_right (le_of_not_ge ht)] using hLower (w T) hInside

theorem planar_ae_stoppedHeight_lower (hD : IsOpen D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {z : Ambient (n + 1)} (hz : z ∈ D)
    (T : Time) :
    ∀ᵐ w ∂euclideanWiener (n + 1) z, -H ≤ planarHeight (w (boundedExitTime D T w)) :=
  (planar_ae_stoppedHeight_lower_all hD hLower hz).mono fun _ hw ↦ hw T

theorem planar_ae_exitHeight_lower_of_mem (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {z : Ambient (n + 1)} (hz : z ∈ D) :
    ∀ᵐ w ∂euclideanWiener (n + 1) z, -H ≤ planarHeight (exitPoint D w) :=
  (planar_ae_exitHeight_bounds hD hUpper hLower z).mono fun _ hw ↦
    (min_eq_left (hLower z hz)) ▸ hw.1

/-- The exit law agrees with the law of the exit point when exit is almost sure. -/
theorem integral_exitPoint_eq_harmonicMeasure {m : ℕ} {U : Set (Ambient m)}
    (hU : IsOpen U) (z : Ambient m)
    (hFinite : ∀ᵐ w ∂euclideanWiener m z, exitTime U w ≠ ⊤)
    {f : Ambient m → ℝ} (hf : Measurable f) :
    (∫ w, f (exitPoint U w) ∂euclideanWiener m z) = ∫ x, f x ∂harmonicMeasure U z := by
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hFinite]
  exact (integral_map (measurable_exitPoint hU).aemeasurable hf.aestronglyMeasurable).symm

theorem planar_harmonicMeasure_ae_height_bounds (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (z : Ambient (n + 1)) :
    ∀ᵐ x ∂harmonicMeasure D z, min (-H) (planarHeight z) ≤ planarHeight x ∧
      planarHeight x ≤ 0 := by
  rw [harmonicMeasure_eq_firstExitLaw,
    firstExitLaw_eq_map_of_ae_finiteExit _ _ (planar_ae_finiteExit z hLower)]
  apply (ae_map_iff (measurable_exitPoint hD).aemeasurable ?_).2
  · exact planar_ae_exitHeight_bounds hD hUpper hLower z
  · exact (measurableSet_le measurable_const continuous_planarHeight.measurable).inter
      (measurableSet_le continuous_planarHeight.measurable measurable_const)

/-- Expected normal coordinate at first exit, with the time-zero convention outside the domain. -/
def meanExitHeight (D : Set (Ambient (n + 1))) (z : Ambient (n + 1)) : ℝ :=
  ∫ x, planarHeight x ∂harmonicMeasure D z

theorem meanExitHeight_eq_of_notMem (hD : IsOpen D) {z : Ambient (n + 1)} (hz : z ∉ D) :
    meanExitHeight D z = planarHeight z := by
  rw [meanExitHeight, harmonicMeasure_of_notMem hD hz,
    integral_dirac _ _]

theorem measurable_meanExitHeight (hD : IsOpen D) : Measurable (meanExitHeight D) := by
  let κ : Kernel (Ambient (n + 1)) (Ambient (n + 1)) :=
    ⟨harmonicMeasure D, Measure.measurable_of_measurable_coe _ fun _ hS ↦
      measurable_harmonicMeasure_apply hD hS⟩
  exact (continuous_planarHeight.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private theorem planar_harmonicMeasure_ae_norm_height_le (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (z : Ambient (n + 1)) :
    ∀ᵐ x ∂harmonicMeasure D z, ‖planarHeight x‖ ≤ max H ‖z‖ := by
  filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower z] with x hx
  have hz : -‖z‖ ≤ planarHeight z := by
    have hn : |planarHeight z| ≤ ‖z‖ := PiLp.norm_apply_le z (Fin.last n)
    exact (abs_le.mp hn).1
  rw [Real.norm_eq_abs, abs_of_nonpos hx.2]
  have hmin : -(max H ‖z‖) ≤ min (-H) (planarHeight z) :=
    le_min (neg_le_neg (le_max_left _ _)) ((neg_le_neg (le_max_right _ _)).trans hz)
  exact neg_le_of_neg_le (hmin.trans hx.1)

theorem integrable_planarHeight_harmonicMeasure (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (z : Ambient (n + 1)) : Integrable planarHeight (harmonicMeasure D z) := by
  let : IsProbabilityMeasure (harmonicMeasure D z) :=
    firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit z hLower)
  apply (integrable_const (max H ‖z‖)).mono continuous_planarHeight.measurable.aestronglyMeasurable
  exact (planar_harmonicMeasure_ae_norm_height_le hD hUpper hLower z).mono
    (fun _ h ↦ h.trans (le_abs_self _))

theorem norm_meanExitHeight_le (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (z : Ambient (n + 1)) :
    ‖meanExitHeight D z‖ ≤ max H ‖z‖ := by
  let : IsProbabilityMeasure (harmonicMeasure D z) :=
    firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit z hLower)
  simpa only [meanExitHeight, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (planar_harmonicMeasure_ae_norm_height_le hD hUpper hLower z)

theorem locallyIntegrable_meanExitHeight (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) : LocallyIntegrable (meanExitHeight D) volume := by
  have hMajorant : Continuous (fun z : Ambient (n + 1) ↦ max H ‖z‖) :=
    continuous_const.max continuous_norm
  apply hMajorant.locallyIntegrable.mono (measurable_meanExitHeight hD).aestronglyMeasurable
  exact ae_of_all _ fun z ↦ (norm_meanExitHeight_le hD hUpper hLower z).trans (le_abs_self _)

theorem locallyIntegrable_planarPotential (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) :
    LocallyIntegrable (fun z ↦ planarHeight z - meanExitHeight D z) volume :=
  continuous_planarHeight.locallyIntegrable.sub (locallyIntegrable_meanExitHeight hD hUpper hLower)

theorem integrable_test_mul_meanExitHeight (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {test : Ambient (n + 1) → ℝ}
    (hTest : Continuous test) (hCompact : HasCompactSupport test) :
    Integrable (fun z ↦ test z * meanExitHeight D z) volume := by
  have h := (locallyIntegrable_meanExitHeight hD hUpper hLower)
    |>.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) hTest hCompact
  simpa only [smul_eq_mul] using h

theorem integrable_bounded_test_mul_meanExitHeight (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {test : Ambient (n + 1) → ℝ} (hTest : Measurable test) (hCompact : HasCompactSupport test)
    {C : ℝ} (hBound : ∀ z, ‖test z‖ ≤ C) :
    Integrable (fun z ↦ test z * meanExitHeight D z) volume := by
  let K := tsupport test
  have hK : IsCompact K := hCompact
  have hInd : K.indicator (fun z ↦ test z * meanExitHeight D z) =
      (fun z ↦ test z * meanExitHeight D z) := by
    apply indicator_eq_self.2
    apply Function.support_subset_iff'.2
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  rw [← hInd, integrable_indicator_iff hK.measurableSet]
  have hInt := (locallyIntegrable_meanExitHeight hD hUpper hLower).integrableOn_isCompact hK
  exact (hInt.const_mul C).mono (hTest.mul (measurable_meanExitHeight hD)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hBound z).trans (le_abs_self _)) (norm_nonneg _))

theorem integral_affine_exitHeight (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) {g : ℝ → ℝ} {a : ℝ}
    (hg : Measurable g) (hAffine : ∀ y ≤ 0, g y = a - y) (z : Ambient (n + 1)) :
    (∫ w, g (planarHeight (exitPoint D w)) ∂euclideanWiener (n + 1) z) =
      a - meanExitHeight D z := by
  let : IsProbabilityMeasure (harmonicMeasure D z) :=
    firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit z hLower)
  calc
    _ = ∫ x, g (planarHeight x) ∂harmonicMeasure D z :=
      integral_exitPoint_eq_harmonicMeasure hD z (planar_ae_finiteExit z hLower)
        (f := fun x ↦ g (planarHeight x)) (hg.comp continuous_planarHeight.measurable)
    _ = _ := ?_

  have hAe : ∀ᵐ x ∂harmonicMeasure D z, g (planarHeight x) = a - planarHeight x :=
    (planar_harmonicMeasure_ae_height_bounds hD hUpper hLower z).mono
      fun x hx ↦ hAffine _ hx.2
  rw [integral_congr_ae hAe, integral_sub (integrable_const a)
    (integrable_planarHeight_harmonicMeasure hD hUpper hLower z)]
  simp only [integral_const, probReal_univ, one_smul, meanExitHeight]

end

end Harmonic
