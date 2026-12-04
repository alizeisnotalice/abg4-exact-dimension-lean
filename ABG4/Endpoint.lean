module

public import Harmonic.EuclideanWiener
public import Harmonic.MeasureDimension
public import ABG4.Schedule
public import ABG4.LocalDimension
public import ABG4.Calibration

@[expose] public section

noncomputable section
namespace ABG4
open MeasureTheory Filter Harmonic
open scoped Topology NNReal ENNReal

/-- Physical cylinder estimates for the given measure and schedule. Widths and
ball radii are expressed as positive logarithmic clocks. Masses are evaluated
with the supplied measure itself, including all its paths. -/
def CylinderEstimates {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (z : X) (p h₀ h₁ χ₀ χ₁ : ℝ) : Prop :=
  ∃ (K : ℕ → Set X) (clock inner outer : ℕ → ℝ),
      (∀ n, 0 < μ.real (K n)) ∧
      (∀ᶠ n in atTop, Metric.ball z (Real.exp (-(inner n))) ≤ᵐ[μ] K n) ∧
      (∀ᶠ n in atTop, K n ≤ᵐ[μ] Metric.ball z (Real.exp (-(outer n)))) ∧
      Tendsto (fun n : ℕ => -Real.log (μ.real (K n))/n -
        mix ((prefixCount p n : ℝ)/n) h₀ h₁) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => clock n/n -
        mix ((prefixCount p n : ℝ)/n) χ₀ χ₁) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => inner n/n - clock n/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => outer n/n - clock n/n) atTop (𝓝 0)

theorem mixed_local_dimension {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {z : X}
    (support : ∀ r > 0, 0 < μ.real (Metric.ball z r))
    {p h₀ h₁ χ₀ χ₁ : ℝ} (hp : 0 ≤ p) (hple : p ≤ 1)
    (hh : 0 < mix p h₀ h₁) (hc : 0 < mix p χ₀ χ₁)
    (H : CylinderEstimates μ z p h₀ h₁ χ₀ χ₁) :
    Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 (mix p h₀ h₁ / mix p χ₀ χ₁)) := by
  obtain ⟨K, C, U, L, mass, inner, outer, hi, hC, hU, hL⟩ := H
  have f := prefix_frequency hp hple
  have m (x y : ℝ) :
      Tendsto (fun n : ℕ => mix ((prefixCount p n : ℝ)/n) x y) atTop (𝓝 (mix p x y)) :=
    ((tendsto_const_nhds.sub f).mul_const x).add (f.mul_const y)
  have c : Tendsto (fun n : ℕ => C n/n) atTop (𝓝 (mix p χ₀ χ₁)) := by
    simpa only [sub_add_cancel, zero_add] using hC.add (m χ₀ χ₁)
  apply cylinder_to_ball μ z K U L support mass inner outer hh hc
  · simpa only [sub_add_cancel, zero_add] using hi.add (m h₀ h₁)
  · simpa only [sub_add_cancel, zero_add] using hU.add c
  · simpa only [sub_add_cancel, zero_add] using hL.add c

/-- The calibrated cylinder estimates give the exact exponent for a finite
law, including an isolated root aperture restriction. -/
theorem ae_endpoint_of_cylinder_estimates (μ : Measure (Ambient 3)) [IsFiniteMeasure μ]
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁)
    (surplus : endpoint*χ₁ < h₁)
    (H : ∀ᵐ z ∂μ, CylinderEstimates μ z
      (density endpoint (2*χ₀) χ₀ h₁ χ₁) (2*χ₀) h₁ χ₀ χ₁) :
    ∀ᵐ z ∂μ, Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 endpoint) := by
  have c := calibration (s := endpoint) (h₀ := 2*χ₀)
    (mul_le_mul_of_nonneg_right two_lt_endpoint.le c₀.le) surplus c₀ c₁
  obtain ⟨p0, p1, cc, he⟩ := c
  let p := density endpoint (2*χ₀) χ₀ h₁ χ₁
  have hpositive : 0 < endpoint := by linarith [two_lt_endpoint]
  have ih : 0 < mix p (2*χ₀) h₁ := by
    have H' := (div_eq_iff cc.ne').mp he
    exact H' ▸ mul_pos hpositive cc
  filter_upwards [H, (show ∀ᵐ z ∂μ, z ∈ μ.support from Measure.support_mem_ae)] with z hz hs
  have su (r : ℝ) (hr : 0 < r) : 0 < μ.real (Metric.ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).1 hs _ (Metric.ball_mem_nhds z hr)).ne'
      (measure_ne_top _ _)
  have q := mixed_local_dimension μ su p0 p1.le ih cc hz
  simpa only [he] using q

/-- Conditional endpoint theorem for the whole canonical first-exit measure
in dimension three. The physical estimates concern this very law. -/
theorem brownian_endpoint_of_cylinder_estimates (D : Set (Ambient 3)) (pole : Ambient 3)
    (hOpen : IsOpen D) (hbounded : Bornology.IsBounded D)
    (hpole : pole ∈ D) {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁)
    (surplus : endpoint*χ₁ < h₁)
    (H : ∀ᵐ z ∂harmonicMeasure D pole, CylinderEstimates (harmonicMeasure D pole) z
      (density endpoint (2*χ₀) χ₀ h₁ χ₁) (2*χ₀) h₁ χ₀ χ₁) :
    harmonicMeasure D pole (frontier D)ᶜ = 0 ∧
    (∀ᵐ z ∂harmonicMeasure D pole,
      Tendsto (localDimensionQuotient (harmonicMeasure D pole) z) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension (harmonicMeasure D pole) = ENNReal.ofReal endpoint := by
  let μ := harmonicMeasure D pole
  let _ : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) pole hOpen hbounded
  have loc := ae_endpoint_of_cylinder_estimates μ c₀ c₁ surplus H
  have hpositive : 0 < endpoint := by linarith [two_lt_endpoint]
  refine ⟨harmonicMeasure_frontier_compl hOpen hpole, loc, ?_⟩
  let d : ℝ≥0 := ⟨endpoint, hpositive.le⟩
  calc
    upperHausdorffDimension μ = (d : ℝ≥0∞) :=
      upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient (NeZero.ne μ) loc
    _ = ENNReal.ofReal (d : ℝ) := by simp
end ABG4
