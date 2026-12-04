module

public import Harmonic.MeasureDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ABG4
open Harmonic MeasureTheory Filter Set
open scoped Topology

/-- Two-sided comparison of true masses by fixed positive constants preserves
the exact exponent pointwise at the specified point. -/
theorem local_dimension_comparison {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) (z : X) {d c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν.real (Metric.ball z r))
    (cmp : ∀ᶠ r : ℝ in 𝓝[>] 0, c*ν.real (Metric.ball z r) ≤ μ.real (Metric.ball z r) ∧
      μ.real (Metric.ball z r) ≤ C*ν.real (Metric.ball z r))
    (h : Tendsto (localDimensionQuotient ν z) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 d) := by
  have bound (a : ℝ) : Tendsto (fun r => (Real.log a + Real.log (ν.real (Metric.ball z r))) /
      Real.log r) (𝓝[>] 0) (𝓝 d) := by
    simpa [add_div, localDimensionQuotient, measureReal_def] using
      ((Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log a)).add h)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.log r < 0 :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound C) (bound c)
  · filter_upwards [hv, cmp, hr] with r hv hc' hr'
    have hμ := (mul_pos hc hv).trans_le hc'.1
    change _ / _ ≤ _ / _
    apply (div_le_div_right_of_neg hr').mpr
    rw [← Real.log_mul hC.ne' hv.ne']
    exact Real.log_le_log hμ hc'.2
  · filter_upwards [hv, cmp, hr] with r hv hc' hr'
    change _ / _ ≤ _ / _
    apply (div_le_div_right_of_neg hr').mpr
    rw [← Real.log_mul hc.ne' hv.ne']
    exact Real.log_le_log (mul_pos hc hv) hc'.1

/-- The full law has the patch exponent once a countable measurable cover
carries its mass and each restriction has the exponent locally for the
ambient law. Six cube faces are a finite instance. -/
theorem assemble_full_patch_law {X ι : Type*} [MetricSpace X] [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (patch : ι → Set X) (meas : ∀ i, MeasurableSet (patch i))
    (full : ∀ᵐ x ∂μ, x ∈ ⋃ i, patch i) {d : ℝ}
    (hloc : ∀ i, ∀ᵐ x ∂μ.restrict (patch i),
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) := by
  have P (i : ι) := (ae_restrict_iff' (meas i)).mp (hloc i)
  filter_upwards [full, ae_all_iff.mpr P] with x hx hgood
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact hgood i hi
end ABG4
