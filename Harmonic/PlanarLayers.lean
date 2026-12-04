module

public import Harmonic.VaryingDomains
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Planar entrance from horizontal layers

Continuation from a positive horizontal layer preserves the integrated exit
measure. The half-space entrance kernel is a translated probability, and
horizontal Lebesgue measure is invariant under every such translation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

@[expose] public section

namespace Harmonic

noncomputable section

/-- The point with horizontal coordinate `x` and height `v`. -/
def horizontalLayer {n : ℕ} (v : ℝ) (x : Ambient n) : Ambient (n + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp v)

@[simp] theorem horizontalLayer_zero {n : ℕ} (x : Ambient n) :
    horizontalLayer 0 x = planeEmbed x := rfl

@[simp] theorem horizontalLayer_height {n : ℕ} (v : ℝ) (x : Ambient n) :
    (horizontalLayer v x).ofLp (Fin.last n) = v := by
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) x.ofLp v (Fin.last n) = v
  exact Fin.snoc_last _ _

@[simp] theorem dropLast_horizontalLayer {n : ℕ} (v : ℝ) (x : Ambient n) :
    dropLast (horizontalLayer v x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) x.ofLp v i.castSucc = x.ofLp i
  exact Fin.snoc_castSucc _ _ _

private theorem horizontalLayer_split {n : ℕ} (z : Ambient (n + 1)) :
    horizontalLayer (z.ofLp (Fin.last n)) (dropLast z) = z := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact horizontalLayer_height _ _
  · change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (dropLast z).ofLp
      (z.ofLp (Fin.last n)) j.castSucc = z.ofLp j.castSucc
    exact Fin.snoc_castSucc _ _ _

theorem continuous_horizontalLayer {n : ℕ} :
    Continuous (fun p : ℝ × Ambient n ↦ horizontalLayer p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc_last] using (continuous_fst : Continuous fun p : ℝ × Ambient n ↦ p.1)
  · simpa [Fin.snoc_castSucc, Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
        (continuous_snd : Continuous fun p : ℝ × Ambient n ↦ p.2)

private theorem measurePreserving_verticalSplit (n : ℕ) :
    MeasurePreserving (fun z : Ambient (n + 1) ↦ (z.ofLp (Fin.last n), dropLast z))
      volume ((volume : Measure ℝ).prod (volume : Measure (Ambient n))) := by
  have hSplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
    (PiLp.volume_preserving_ofLp (Fin (n + 1)))
  have hProduct := (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (PiLp.volume_preserving_toLp (Fin n))
  convert hProduct.comp hSplit using 1
  funext z
  refine Prod.ext rfl ?_
  apply WithLp.ofLp_injective 2
  funext i
  change z.ofLp i.castSucc = z.ofLp ((Fin.last n).succAbove i)
  rw [Fin.succAbove_last_apply]

/-- Euclidean Lebesgue integration splits into integration over the height
and horizontal Lebesgue integration on each layer. -/
theorem lintegral_volume_horizontalLayers {n : ℕ} {f : Ambient (n + 1) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ v : ℝ, ∫⁻ x : Ambient n, f (horizontalLayer v x) := by
  let g := fun p : ℝ × Ambient n ↦ f (horizontalLayer p.1 p.2)
  have hg : Measurable g := hf.comp continuous_horizontalLayer.measurable
  have hp := measurePreserving_verticalSplit n
  calc
    _ = ∫⁻ z, g (z.ofLp (Fin.last n), dropLast z) := by simp [g, horizontalLayer_split]
    _ = ∫⁻ p, g p ∂(volume : Measure ℝ).prod (volume : Measure (Ambient n)) := by
      rw [← hp.map_eq, lintegral_map hg hp.measurable]
    _ = _ := lintegral_prod g hg.aemeasurable

private def layerHitTime (v : ℝ) (w : Path ℝ) : Time :=
  (exitTime (Ioi (-v)) w).toNNReal

private theorem measurable_layerHitTime (v : ℝ) : Measurable (layerHitTime v) :=
  ENNReal.measurable_toNNReal.comp (measurable_exitTime isOpen_Ioi)

private def horizontalNoise (n : ℕ) (v : ℝ) (p : Path ℝ × Path (Ambient n)) : Ambient n :=
  p.2 (layerHitTime v p.1)

private theorem measurable_horizontalNoise (n : ℕ) (v : ℝ) :
    Measurable (horizontalNoise n v) :=
  continuous_eval.measurable.comp
    (measurable_snd.prodMk ((measurable_layerHitTime v).comp measurable_fst))

private theorem halfSpaceEntrance_horizontalLayer {n : ℕ} (v : ℝ) (x : Ambient n) :
    halfSpaceEntrance (horizontalLayer v x) =
      (wienerMeasure.prod (euclideanWiener n (0 : Ambient n))).map
        (fun p ↦ x + horizontalNoise n v p) := by
  have hTranslate : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hProduct :
      wienerMeasure.prod (euclideanWiener n x) =
        (wienerMeasure.prod (euclideanWiener n 0)).map (Prod.map id (translatePath x)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hTranslate,
      Measure.map_id, map_translatePath_euclideanWiener]
  rw [halfSpaceEntrance_eq_independent_eval, horizontalLayer_height, dropLast_horizontalLayer]
  change (wienerMeasure.prod (euclideanWiener n x)).map (horizontalNoise n v) = _
  rw [hProduct, Measure.map_map (measurable_horizontalNoise n v) (measurable_id.prodMap hTranslate)]
  congr 1
  funext p
  change translatePath x p.2 (layerHitTime v p.1) = x + horizontalNoise n v p
  rw [translatePath_apply]
  rfl

/-- Horizontal Lebesgue integration of exits started on a fixed nonnegative
layer gives the same Borel mass as planar entrance from height zero. -/
theorem planarEntranceMeasure_apply_eq_layer {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {v : ℝ} (hv : 0 ≤ v) {S : Set (Ambient (n + 1))} (hS : MeasurableSet S) :
    planarEntranceMeasure hD S = ∫⁻ x, harmonicMeasure D (horizontalLayer v x) S := by
  rcases hv.eq_or_lt with rfl | hv
  · simpa only [horizontalLayer_zero] using planarEntranceMeasure_apply hD hS
  let μ := wienerMeasure.prod (euclideanWiener n (0 : Ambient n))
  let f := fun x : Ambient n ↦ harmonicMeasure D (planeEmbed x) S
  have hf : Measurable f := (measurable_harmonicMeasure_apply hD hS).comp
    (continuous_planeEmbed n).measurable
  have hShift (x : Ambient n) : Measurable (fun p ↦ x + horizontalNoise n v p) :=
    measurable_const.add (measurable_horizontalNoise n v)
  have hPole (x : Ambient n) : horizontalLayer v x ∈ upperHalfSpace n := by
    change 0 < (horizontalLayer v x).ofLp (Fin.last n)
    simpa only [horizontalLayer_height] using hv
  have hConvolution (x : Ambient n) : harmonicMeasure D (horizontalLayer v x) S =
      ∫⁻ p, f (x + horizontalNoise n v p) ∂μ := by
    rw [harmonicMeasure_nested_apply_of_ae_finite (horizontalLayer v x)
      (isOpen_upperHalfSpace n) hD hSub
      (fun z ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower) hS,
      ← map_planeEmbed_halfSpaceEntrance _ (hPole x),
      lintegral_map (measurable_harmonicMeasure_apply hD hS) (continuous_planeEmbed n).measurable]
    change (∫⁻ y, f y ∂halfSpaceEntrance (horizontalLayer v x)) = _
    rw [halfSpaceEntrance_horizontalLayer, lintegral_map hf (hShift x)]
  have hJoint : Measurable (fun p : Ambient n × (Path ℝ × Path (Ambient n)) ↦
      f (p.1 + horizontalNoise n v p.2)) :=
    hf.comp (measurable_fst.add ((measurable_horizontalNoise n v).comp measurable_snd))
  symm
  calc
    _ = ∫⁻ x, ∫⁻ p, f (x + horizontalNoise n v p) ∂μ := lintegral_congr hConvolution
    _ = ∫⁻ p, (∫⁻ x, f (x + horizontalNoise n v p)) ∂μ :=
      lintegral_lintegral_swap hJoint.aemeasurable
    _ = ∫⁻ _ : Path ℝ × Path (Ambient n), (∫⁻ x, f x) ∂μ := by
      apply lintegral_congr
      intro p
      exact lintegral_add_right_eq_self (μ := volume) f (horizontalNoise n v p)
    _ = ∫⁻ x, f x := by rw [lintegral_const, measure_univ, mul_one]
    _ = _ := (planarEntranceMeasure_apply hD hS).symm

/-- The first-exit kernel indexed by every Euclidean starting point. -/
def exitKernel {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D) :
    Kernel (Ambient n) (Ambient n) :=
  ⟨harmonicMeasure D, Measure.measurable_of_measurable_coe _ fun _ hS ↦
    measurable_harmonicMeasure_apply hD hS⟩

@[simp] theorem exitKernel_apply {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D) (z : Ambient n) :
    exitKernel hD z = harmonicMeasure D z := rfl

theorem exitKernel_isMarkov {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n)) :
    IsMarkovKernel (exitKernel hD) :=
  ⟨fun z ↦ firstExitLaw_isProbabilityMeasure hD _
    (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower)⟩

/-- Averaging the layer identity against any normalized nonnegative height
density supported at nonnegative heights gives the weighted initial exit law. -/
theorem planarEntranceMeasure_apply_eq_verticalDensity {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hSupport : ∀ v < 0, ρ v = 0)
    (hMass : ∫⁻ v, ρ v = 1)
    {S : Set (Ambient (n + 1))} (hS : MeasurableSet S) :
    planarEntranceMeasure hD S =
      ∫⁻ z, ρ (z.ofLp (Fin.last n)) * harmonicMeasure D z S := by
  have hHarmonic := measurable_harmonicMeasure_apply hD hS
  have hHeight := (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).measurable
  have hWeighted : Measurable (fun z ↦ ρ (z.ofLp (Fin.last n)) * harmonicMeasure D z S) :=
    (hρ.comp hHeight).mul hHarmonic
  symm
  rw [lintegral_volume_horizontalLayers hWeighted]
  calc
    _ = ∫⁻ v : ℝ, ρ v * planarEntranceMeasure hD S := by
      apply lintegral_congr
      intro v
      simp only [horizontalLayer_height]
      have hLayer : Measurable (fun x : Ambient n ↦ harmonicMeasure D (horizontalLayer v x) S) :=
        hHarmonic.comp (continuous_horizontalLayer.comp
          ((continuous_const : Continuous (fun _ : Ambient n ↦ v)).prodMk continuous_id)).measurable
      rw [lintegral_const_mul _ hLayer]
      by_cases hv : 0 ≤ v
      · rw [planarEntranceMeasure_apply_eq_layer hD hSub hLower hv hS]
      · rw [hSupport v (lt_of_not_ge hv), zero_mul, zero_mul]
    _ = _ := by rw [lintegral_mul_const _ hρ, hMass, one_mul]

/-- The planar entrance measure is the actual first-exit measure of a
normalized nonnegative vertical density. -/
theorem planarEntranceMeasure_eq_bind_verticalDensity {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hSupport : ∀ v < 0, ρ v = 0)
    (hMass : ∫⁻ v, ρ v = 1) :
    planarEntranceMeasure hD =
      (volume.withDensity (fun z : Ambient (n + 1) ↦ ρ (z.ofLp (Fin.last n)))).bind (exitKernel hD) := by
  ext S hS
  have hHeight := (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).measurable
  have hDensity : Measurable (fun z : Ambient (n + 1) ↦ ρ (z.ofLp (Fin.last n))) :=
    hρ.comp hHeight
  rw [Measure.bind_apply hS (exitKernel hD).aemeasurable]
  exact (planarEntranceMeasure_apply_eq_verticalDensity hD hSub hLower hρ hSupport hMass hS).trans
    (lintegral_withDensity_eq_lintegral_mul volume hDensity ((exitKernel hD).measurable_coe hS)).symm

/-- Nonnegative test functions can be evaluated by first taking their
Brownian exit expectation at each point of the vertical density. -/
theorem lintegral_planarEntranceMeasure_eq_verticalDensity {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hSupport : ∀ v < 0, ρ v = 0)
    (hMass : ∫⁻ v, ρ v = 1) {f : Ambient (n + 1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂planarEntranceMeasure hD) =
      ∫⁻ z, ρ (z.ofLp (Fin.last n)) * (∫⁻ y, f y ∂harmonicMeasure D z) := by
  have hHeight := (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).measurable
  have hDensity : Measurable (fun z : Ambient (n + 1) ↦ ρ (z.ofLp (Fin.last n))) :=
    hρ.comp hHeight
  rw [planarEntranceMeasure_eq_bind_verticalDensity hD hSub hLower hρ hSupport hMass,
    Measure.lintegral_bind (exitKernel hD).aemeasurable hf.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul volume hDensity
    (hf.lintegral_kernel (κ := exitKernel hD))

/-- Signed integrable planar-flux tests can be evaluated by averaging their
first-exit expectations against the same vertical starting density. -/
theorem integral_planarEntranceMeasure_eq_verticalDensity {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hSupport : ∀ v < 0, ρ v = 0)
    (hMass : ∫⁻ v, ρ v = 1)
    {f : Ambient (n + 1) → ℝ} (hf : Integrable f (planarEntranceMeasure hD)) :
    (∫ y, f y ∂planarEntranceMeasure hD) =
      ∫ z, (∫ y, f y ∂harmonicMeasure D z)
        ∂volume.withDensity (fun z : Ambient (n + 1) ↦ ρ (z.ofLp (Fin.last n))) := by
  rw [planarEntranceMeasure_eq_bind_verticalDensity hD hSub hLower hρ hSupport hMass,
    Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

/-- The exit expectation of a signed flux-integrable test is integrable
against the vertical starting density. -/
theorem integrable_exitExpectation_verticalDensity {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (hSupport : ∀ v < 0, ρ v = 0)
    (hMass : ∫⁻ v, ρ v = 1)
    {f : Ambient (n + 1) → ℝ} (hf : Integrable f (planarEntranceMeasure hD)) :
    Integrable (fun z ↦ ∫ y, f y ∂harmonicMeasure D z)
      (volume.withDensity (fun z : Ambient (n + 1) ↦ ρ (z.ofLp (Fin.last n)))) := by
  rw [planarEntranceMeasure_eq_bind_verticalDensity hD hSub hLower hρ hSupport hMass,
    Measure.comp_eq_comp_const_apply] at hf
  exact hf.integral_comp

/-- From any positive-height pole, the first-exit law and the integrated
planar entrance measure are mutually absolutely continuous. -/
theorem harmonicMeasure_planarEntranceMeasure_absolutelyContinuous {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D)
    {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n) :
    harmonicMeasure D p ≪ planarEntranceMeasure hD ∧
      planarEntranceMeasure hD ≪ harmonicMeasure D p := by
  have hNull {S : Set (Ambient (n + 1))} (hS : MeasurableSet S) :
      harmonicMeasure D p S = 0 ↔ planarEntranceMeasure hD S = 0 :=
    (harmonicMeasure_null_iff_planar_entrance hD hSub hLower p hp hS).trans
      (congrArg (· = 0) (planarEntranceMeasure_apply hD hS)).symm.to_iff
  exact ⟨Measure.AbsolutelyContinuous.mk fun _ hS ↦ (hNull hS).mpr,
    Measure.AbsolutelyContinuous.mk fun _ hS ↦ (hNull hS).mp⟩

end

end Harmonic
