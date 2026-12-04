module

public import Harmonic.MeasureDimension
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Exact local dimension is an invariant of the measure class. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

@[expose] public section

namespace Harmonic

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The local-dimension quotient computed using closed metric balls. -/
noncomputable def closedLocalDimensionQuotient (μ : Measure X) (x : X) (r : ℝ) : ℝ :=
  Real.log (μ (closedBall x r)).toReal / Real.log r

private theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [mul_zero, id_eq] using
      (tendsto_id.const_mul c : Tendsto (fun r : ℝ => c * r) (𝓝 0) (𝓝 (c * 0))).mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hc hr

private theorem tendsto_log_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.log (c * r) / Real.log r) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  have h' : Tendsto (fun r : ℝ => Real.log c / Real.log r + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add] using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with r hr hr1
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr hr1).ne
  rw [Real.log_mul hc.ne' hr.ne', add_div, div_self hlog]

private theorem tendsto_logQuotient_rescale {a : ℝ → ℝ} {d c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun r : ℝ => a r / Real.log r) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun r : ℝ => a (c * r) / Real.log r) (𝓝[>] 0) (𝓝 d) := by
  have hc₀ := tendsto_const_mul_nhdsGT_zero hc
  have hmul := (h.comp hc₀).mul (tendsto_log_mul_div_log hc)
  have hmul' : Tendsto (fun r : ℝ => (a (c * r) / Real.log (c * r)) *
      (Real.log (c * r) / Real.log r)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [mul_one, Function.comp_apply] using hmul
  refine hmul'.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hc₀.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)))] with r hr hr1
  have hlog : Real.log (c * r) ≠ 0 := (Real.log_neg (mul_pos hc hr) hr1).ne
  change a (c * r) / Real.log (c * r) * (Real.log (c * r) / Real.log r) = _
  field_simp [hlog]

omit [MetricSpace X] in
private theorem measureLogQuotient_anti {μ : Measure X} [IsFiniteMeasure μ]
    {s t : Set X} (hst : s ⊆ t) (hs : 0 < μ s)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.log (μ t).toReal / Real.log r ≤ Real.log (μ s).toReal / Real.log r := by
  simp only [div_eq_mul_inv]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (Real.log_neg hr hr1).le)
  exact Real.log_le_log (ENNReal.toReal_pos hs.ne' (measure_ne_top μ s))
    (ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono hst))

private theorem measure_ball_pos_of_mem_support {μ : Measure X} {x : X}
    (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball x r) :=
  (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hr)

private theorem measure_closedBall_pos_of_mem_support {μ : Measure X} {x : X}
    (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (closedBall x r) :=
  (measure_ball_pos_of_mem_support hx hr).trans_le (measure_mono ball_subset_closedBall)

/-- At a point in the support, open and closed balls give the same finite
local-dimension limits. -/
theorem tendsto_closedLocalDimensionQuotient_iff {μ : Measure X} [IsFiniteMeasure μ]
    {x : X} (hx : x ∈ μ.support) {d : ℝ} :
    Tendsto (closedLocalDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) ↔
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)))
  constructor
  · intro h
    have hu := tendsto_logQuotient_rescale (a := fun r => Real.log (μ (closedBall x r)).toReal)
      (c := 1 / 2) (by norm_num) h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
    · filter_upwards [hnear] with r hr
      exact measureLogQuotient_anti ball_subset_closedBall
        (measure_ball_pos_of_mem_support hx hr.1) hr.1 hr.2
    · filter_upwards [hnear] with r hr
      exact measureLogQuotient_anti (closedBall_subset_ball (by linarith [hr.1]))
        (measure_closedBall_pos_of_mem_support hx (r := (1 / 2) * r) (mul_pos (by norm_num) hr.1)) hr.1 hr.2
  · intro h
    have hl := tendsto_logQuotient_rescale (a := fun r => Real.log (μ (ball x r)).toReal)
      (c := 2) (by norm_num) h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
    · filter_upwards [hnear] with r hr
      exact measureLogQuotient_anti (closedBall_subset_ball (by linarith [hr.1]))
        (measure_closedBall_pos_of_mem_support hx hr.1) hr.1 hr.2
    · filter_upwards [hnear] with r hr
      exact measureLogQuotient_anti ball_subset_closedBall
        (measure_ball_pos_of_mem_support hx hr.1) hr.1 hr.2

/-- At a common support point, a finite positive closed-ball mass-ratio limit
makes the closed-ball logarithmic quotients differ by a term tending to zero. -/
theorem tendsto_closedLocalDimensionQuotient_sub_of_ratio
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x : X} (hμ : x ∈ μ.support) (hν : x ∈ ν.support)
    {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ⊤)
    (h : Tendsto (fun r => μ (closedBall x r) / ν (closedBall x r)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => closedLocalDimensionQuotient μ x r -
      closedLocalDimensionQuotient ν x r) (𝓝[>] 0) (𝓝 0) := by
  have hreal := (ENNReal.continuousAt_toReal ha_top).tendsto.comp h
  have hlog := (Real.continuousAt_log ((ENNReal.toReal_pos ha₀ ha_top).ne')).tendsto.comp hreal
  refine (hlog.div_atBot Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hm : (μ (closedBall x r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos_of_mem_support hμ hr).ne'
      (measure_ne_top μ _)).ne'
  have hn : (ν (closedBall x r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos_of_mem_support hν hr).ne'
      (measure_ne_top ν _)).ne'
  change Real.log ((μ (closedBall x r) / ν (closedBall x r)).toReal) / Real.log r =
    closedLocalDimensionQuotient μ x r - closedLocalDimensionQuotient ν x r
  rw [ENNReal.toReal_div, Real.log_div hm hn, sub_div]
  rfl

end Metric

/-- Under absolute continuity, the Radon–Nikodym derivative is strictly
positive and finite almost everywhere with respect to the dominated measure. -/
theorem ae_rnDeriv_pos_and_finite_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < μ.rnDeriv ν x ∧ μ.rnDeriv ν x < ⊤ :=
  (Measure.rnDeriv_pos hμν).and (hμν.ae_le (Measure.rnDeriv_lt_top μ ν))

section Besicovitch

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Absolute continuity preserves all finite local-dimension limits at almost
every point of the dominated measure, simultaneously for all exponents. -/
theorem ae_localDimensionQuotient_iff_of_absolutelyContinuous (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, ∀ d : ℝ,
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) ↔
        Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d) := by
  have hνsupport : ∀ᵐ x ∂μ, x ∈ ν.support := hμν.ae_le Measure.support_mem_ae
  filter_upwards [(show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae), hνsupport,
    ae_rnDeriv_pos_and_finite_of_absolutelyContinuous hμν,
    hμν.ae_le (Besicovitch.ae_tendsto_rnDeriv μ ν)] with x hxμ hxν hxrn hratio
  intro d
  have hdiff := tendsto_closedLocalDimensionQuotient_sub_of_ratio
    hxμ hxν hxrn.1.ne' hxrn.2.ne hratio
  rw [← tendsto_closedLocalDimensionQuotient_iff hxμ,
    ← tendsto_closedLocalDimensionQuotient_iff hxν]
  constructor
  · intro hμ
    have h := hμ.sub hdiff
    simpa only [sub_zero, sub_sub_cancel] using h
  · intro hν
    have h := hdiff.add hν
    simpa only [zero_add, sub_add_cancel] using h

/-- A finite exact exponent of a measure transfers to each finite measure
absolutely continuous with respect to it. -/
theorem ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
    (hμν : μ ≪ ν) {d : ℝ}
    (hd : ∀ᵐ x ∂ν, Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) := by
  filter_upwards [ae_localDimensionQuotient_iff_of_absolutelyContinuous hμν,
    hμν.ae_le hd] with x hx hdx
  exact (hx d).mpr hdx

/-- Mutual absolute continuity preserves all finite local-dimension limits,
simultaneously, at almost every point with respect to the second measure. -/
theorem ae_localDimensionQuotient_iff_of_mutuallyAbsolutelyContinuous
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    ∀ᵐ x ∂ν, ∀ d : ℝ,
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) ↔
        Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d) :=
  hνμ.ae_le (ae_localDimensionQuotient_iff_of_absolutelyContinuous hμν)

/-- The pointwise equivalence also holds at almost every point with respect
to the first measure. -/
theorem ae_localDimensionQuotient_iff_of_mutuallyAbsolutelyContinuous_left
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    ∀ᵐ x ∂μ, ∀ d : ℝ,
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d) ↔
        Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d) :=
  hμν.ae_le (ae_localDimensionQuotient_iff_of_mutuallyAbsolutelyContinuous hμν hνμ)

/-- Exact dimensionality with a given finite exponent transfers across
mutual absolute continuity. -/
theorem ae_tendsto_localDimensionQuotient_of_mutuallyAbsolutelyContinuous
    (_hμν : μ ≪ ν) (hνμ : ν ≪ μ) {d : ℝ}
    (hd : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂ν, Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d) :=
  ae_tendsto_localDimensionQuotient_of_absolutelyContinuous hνμ hd

/-- Equivalent finite Borel measures have the same almost-everywhere exact
dimension whenever either one has such a dimension. -/
theorem ae_tendsto_localDimensionQuotient_iff_of_mutuallyAbsolutelyContinuous
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {d : ℝ} :
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d)) ↔
      ∀ᵐ x ∂ν, Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 d) :=
  ⟨ae_tendsto_localDimensionQuotient_of_mutuallyAbsolutelyContinuous hμν hνμ,
    ae_tendsto_localDimensionQuotient_of_mutuallyAbsolutelyContinuous hνμ hμν⟩

end Besicovitch

end Harmonic
