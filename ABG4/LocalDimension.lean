module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace ABG4
open MeasureTheory Filter
open scoped Topology

private theorem index_cofinal {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => ⌊k*t⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hk)

private theorem rescale {v : ℕ → ℝ} {a k : ℝ} (hk : 0 < k)
    (hv : Tendsto (fun n : ℕ => v n/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ => v ⌊k*t⌋₊ / t) atTop (𝓝 (a*k)) := by
  have H := (hv.comp (index_cofinal hk)).mul (tendsto_nat_floor_mul_div_atTop hk.le)
  refine H.congr' ?_
  filter_upwards [(index_cofinal hk).eventually (eventually_ge_atTop 1)] with t h
  change v ⌊k*t⌋₊ / (⌊k*t⌋₊ : ℝ) * ((⌊k*t⌋₊ : ℝ)/t) = _
  have hn : (⌊k*t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊k*t⌋₊ ≠ 0)
  field_simp

/-- Outer and inner logarithmic radii may have unbounded additive discrepancy.
The only requirement on their growth is a common positive linear rate. -/
theorem log_radius_interpolation {F : ℝ → ℝ} (mono : Monotone F)
    {I U L : ℕ → ℝ} {h χ : ℝ} (hp : 0 < h) (cp : 0 < χ)
    (hi : Tendsto (fun n : ℕ => I n/n) atTop (𝓝 h))
    (hu : Tendsto (fun n : ℕ => U n/n) atTop (𝓝 χ))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ))
    (lo : ∀ᶠ n in atTop, I n ≤ F (U n))
    (up : ∀ᶠ n in atTop, F (L n) ≤ I n) :
    Tendsto (fun t : ℝ => F t/t) atTop (𝓝 (h/χ)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hy' : y/h < 1/χ := (div_lt_div_iff₀ hp cp).2 (by
      have := (lt_div_iff₀ cp).1 hy
      linarith)
    obtain ⟨k, hk₁, hk₂⟩ := exists_between (max_lt hy' (one_div_pos.mpr cp))
    have hk : 0 < k := (le_max_right _ _).trans_lt hk₁
    have hky : y < h*k := by
      have := (div_lt_iff₀ hp).1 ((le_max_left _ _).trans_lt hk₁)
      linarith [mul_comm h k]
    have hc : χ*k < 1 := by simpa [mul_comm] using (lt_div_iff₀ cp).1 hk₂
    filter_upwards [((rescale hk hi).eventually_const_lt hky),
      ((rescale hk hu).eventually_lt_const hc), (index_cofinal hk).eventually lo,
      eventually_gt_atTop (0:ℝ)] with t hi' hu' hl' ht
    have ht' : U ⌊k*t⌋₊ < t := by simpa using (div_lt_iff₀ ht).1 hu'
    exact hi'.trans_le (div_le_div_of_nonneg_right (hl'.trans (mono ht'.le)) ht.le)
  · intro y hy
    have hy' : 1/χ < y/h := (div_lt_div_iff₀ cp hp).2 (by
      have := (div_lt_iff₀ cp).1 hy
      linarith)
    obtain ⟨k, hk₁, hk₂⟩ := exists_between hy'
    have hk : 0 < k := (one_div_pos.mpr cp).trans hk₁
    have hky : h*k < y := by simpa [mul_comm] using (lt_div_iff₀ hp).1 hk₂
    have hc : 1 < χ*k := by simpa [mul_comm] using (div_lt_iff₀ cp).1 hk₁
    filter_upwards [((rescale hk hi).eventually_lt_const hky),
      ((rescale hk hl).eventually_const_lt hc), (index_cofinal hk).eventually up,
      eventually_gt_atTop (0:ℝ)] with t hi' hl' hu' ht
    have ht' : t < L ⌊k*t⌋₊ := by simpa using (lt_div_iff₀ ht).1 hl'
    exact (div_le_div_of_nonneg_right ((mono ht'.le).trans hu') ht.le).trans_lt hi'

/-- Cylinder-to-ball transfer for an actual finite measure on a metric space.
Both containments are taken up to sets of measure zero. -/
theorem cylinder_to_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (K : ℕ → Set X) (U L : ℕ → ℝ)
    (support : ∀ r > 0, 0 < μ.real (Metric.ball z r)) (mass : ∀ n, 0 < μ.real (K n))
    (inner : ∀ᶠ n in atTop, Metric.ball z (Real.exp (-(U n))) ≤ᵐ[μ] K n)
    (outer : ∀ᶠ n in atTop, K n ≤ᵐ[μ] Metric.ball z (Real.exp (-(L n))))
    {h χ : ℝ} (hp : 0 < h) (cp : 0 < χ)
    (hi : Tendsto (fun n : ℕ => -Real.log (μ.real (K n))/n) atTop (𝓝 h))
    (hu : Tendsto (fun n : ℕ => U n/n) atTop (𝓝 χ))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ)) :
    Tendsto (fun r : ℝ => Real.log (μ.real (Metric.ball z r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (h/χ)) := by
  let F := fun t : ℝ => -Real.log (μ.real (Metric.ball z (Real.exp (-t))))
  have hm : Monotone F := by
    intro u v huv
    apply neg_le_neg
    apply Real.log_le_log (support _ (Real.exp_pos _))
    exact measureReal_mono (Metric.ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg huv)))
  have l := log_radius_interpolation (F := F) hm hp cp hi hu hl
  have hb : Tendsto (fun t : ℝ => F t/t) atTop (𝓝 (h/χ)) := by
    apply l
    · filter_upwards [inner] with n hn
      exact neg_le_neg (Real.log_le_log (support _ (Real.exp_pos _)) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
    · filter_upwards [outer] with n hn
      exact neg_le_neg (Real.log_le_log (mass n) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
  have ht := hb.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [F, Function.comp_def, Real.exp_log (show 0 < r from hr)]

end ABG4
