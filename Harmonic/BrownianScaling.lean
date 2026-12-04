module

public import Harmonic.EuclideanWiener
import Harmonic.Markov
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Parabolic scaling of the continuous Wiener law

The normalization sends a path started at `p` to time `r² t` and divides
the displacement from `p` by `r`. It preserves Wiener probability at zero.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

namespace Harmonic

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Center and normalize space and time by the Brownian scaling exponents. -/
@[expose] def rescaleCenteredPath (r : Time) (p : E) (path : Path E) : Path E :=
  ⟨fun t ↦ (r : ℝ)⁻¹ • (path (r ^ 2 * t) - p),
    continuous_const.smul ((path.continuous.comp (continuous_const.mul continuous_id)).sub
      continuous_const)⟩

@[simp] theorem rescaleCenteredPath_apply (r : Time) (p : E) (path : Path E) (t : Time) :
    rescaleCenteredPath r p path t = (r : ℝ)⁻¹ • (path (r ^ 2 * t) - p) := rfl

theorem measurable_rescaleCenteredPath [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (r : Time) (p : E) : Measurable (rescaleCenteredPath r p) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  simp only [rescaleCenteredPath_apply]
  exact measurable_const.smul ((ContinuousMap.measurable_eval (r ^ 2 * t)).sub measurable_const)

theorem map_rescaleCenteredPath_wiener (r : Time) (hr : r ≠ 0) :
    wienerMeasure.map (rescaleCenteredPath r (0 : ℝ)) = wienerMeasure := by
  refine scalar_path_measure_eq_of_isPreBrownian ⟨fun times ↦ ?_⟩
    isBrownianReal_wiener.toIsPreBrownianReal
  have hm := measurable_rescaleCenteredPath r (0 : ℝ)
  have hRead : Measurable (fun path : Path ℝ ↦ times.restrict fun t ↦ path t) :=
    .of_eval fun t ↦ ContinuousMap.measurable_eval (t : Time)
  refine ⟨hRead.aemeasurable, ?_⟩
  rw [Measure.map_map hRead hm]
  have h := (isBrownianReal_wiener.toIsPreBrownianReal.smul (pow_ne_zero 2 hr)).hasLaw times
  simpa only [Function.comp_def, Finset.restrict, rescaleCenteredPath_apply, sub_zero,
    smul_eq_mul, NNReal.coe_pow, Real.sqrt_sq NNReal.zero_le_coe] using h.map_eq

theorem map_rescaleCenteredPath_euclideanWiener {n : ℕ} (r : Time) (hr : r ≠ 0) (p : Ambient n) :
    (euclideanWiener n p).map (rescaleCenteredPath r p) = euclideanWiener n 0 := by
  let rescale : ScalarPaths n → ScalarPaths n := fun paths i ↦ rescaleCenteredPath r 0 (paths i)
  have hm : Measurable rescale := .of_eval fun i ↦
    (measurable_rescaleCenteredPath r (0 : ℝ)).comp (measurable_pi_apply i)
  have hMap : (coordinateWiener n).map rescale = coordinateWiener n := by
    rw [coordinateWiener_eq_pi, Measure.pi_map_pi
      (fun _ ↦ (measurable_rescaleCenteredPath r (0 : ℝ)).aemeasurable)]
    simp only [map_rescaleCenteredPath_wiener r hr]
  have hComp : rescaleCenteredPath r p ∘ assemblePaths p = assemblePaths 0 ∘ rescale := by
    funext paths
    ext t i
    simp [rescale, assemblePaths_apply, add_sub_cancel_left]
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_rescaleCenteredPath r p)
    (measurable_assemblePaths p), hComp, ← Measure.map_map (measurable_assemblePaths 0) hm,
    hMap, ← euclideanWiener_eq_map]

end

end Harmonic
