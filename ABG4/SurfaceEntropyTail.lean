module

public import ABG4.SurfaceEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace ABG4

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

noncomputable section

/-- Integrable entropy from summable density-level masses under the weighted
law. The negative part is controlled by the finite reference area. -/
theorem integrable_surface_entropy_of_summable_density_tails {X : Type*} [MeasurableSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {A b : ℝ} (hA : 1 ≤ A) (hb : 1 < b)
    (hTail : ∑' k : ℕ,
      (σ.withDensity (fun x => ENNReal.ofReal (f x))) {x | A*b^k < f x} < ⊤) :
    Integrable (fun x => f x * Real.log (f x)) σ := by
  let ν := σ.withDensity (fun x => ENNReal.ofReal (f x))
  let T (k : ℕ) := {x | A*b^k < f x}
  let s (k : ℕ) : X → ℝ≥0∞ := (T k).indicator fun _ => 1
  have hT (k : ℕ) : MeasurableSet (T k) := measurableSet_lt measurable_const hf
  have hs (k : ℕ) : Measurable (s k) := measurable_const.indicator (hT k)
  have hνFin : ν univ < ⊤ := by
    have hνLow : ν ((T 0)ᶜ) ≤ ENNReal.ofReal A * σ univ := by
      rw [withDensity_apply _ (hT 0).compl]
      calc
        _ ≤ ∫⁻ _x in (T 0)ᶜ, ENNReal.ofReal A ∂σ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hT 0).compl] with x hx
          apply ENNReal.ofReal_le_ofReal
          simpa only [T,mem_compl_iff,mem_ofPred_eq,pow_zero,mul_one,not_lt] using hx
        _ ≤ _ := by rw [setLIntegral_const]; gcongr; exact subset_univ _
    have hνHi : ν (T 0) < ⊤ := (le_tsum (fun k => ν (T k)) 0).trans_lt hTail
    have hSum := measure_union_le (μ := ν) ((T 0)ᶜ) (T 0)
    rw [compl_union_self] at hSum
    exact hSum.trans_lt (ENNReal.add_lt_top.mpr ⟨hνLow.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)),hνHi⟩)
  let _ : IsFiniteMeasure ν := ⟨hνFin⟩
  have hLin : (∫⁻ x, ∑' k, s k x ∂ν) < ⊤ := by
    rw [lintegral_tsum fun k => (hs k).aemeasurable]
    have hOne (k : ℕ) : (∫⁻ x, s k x ∂ν) = ν (T k) := lintegral_indicator_one (hT k)
    simp_rw [hOne]
    exact hTail
  have hbLog : 0 < Real.log b := Real.log_pos hb
  have hALog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hMajor (x : X) : ENNReal.ofReal (max 0 (Real.log (f x))) ≤
      ENNReal.ofReal (Real.log A) + ENNReal.ofReal (Real.log b) * (∑' k, s k x) := by
    by_cases hx : f x ≤ A
    · have hBound : Real.log (f x) ≤ Real.log A := by
        by_cases hf0 : f x = 0
        · simpa [hf0] using hALog
        · exact Real.log_le_log (lt_of_le_of_ne (h0 x) (Ne.symm hf0)) hx
      exact (ENNReal.ofReal_le_ofReal (max_le hALog hBound)).trans (le_add_of_nonneg_right zero_le)
    · have hx' : A < f x := lt_of_not_ge hx
      have hfx : 0 < f x := (zero_lt_one.trans_le hA).trans hx'
      let y := (Real.log (f x)-Real.log A)/Real.log b
      have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hA) hx'.le)) hbLog.le
      let n := ⌈y⌉₊
      have hn : y ≤ (n:ℝ) := Nat.le_ceil y
      have hUpper : max 0 (Real.log (f x)) ≤ Real.log A + Real.log b*n := by
        apply max_le (by positivity)
        have h := (div_le_iff₀ hbLog).mp hn
        linarith only [h]
      have hCount : (n : ℝ≥0∞) ≤ ∑' k, s k x := by
        calc
          _ = ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
          _ = ∑ k ∈ Finset.range n, s k x := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := (Nat.lt_ceil (a := y)).mp (Finset.mem_range.mp hk)
            have hBound := (lt_div_iff₀ hbLog).mp hk'
            have hLog : Real.log (A*b^k) < Real.log (f x) := by
              rw [Real.log_mul (zero_lt_one.trans_le hA).ne' (pow_pos (zero_lt_one.trans hb) _).ne',Real.log_pow]
              linarith only [hBound]
            have hxT : x ∈ T k :=
              (Real.log_lt_log_iff (mul_pos (zero_lt_one.trans_le hA) (pow_pos (zero_lt_one.trans hb) _)) hfx).mp hLog
            exact (indicator_of_mem hxT (fun _ : X => (1:ℝ≥0∞))).symm
          _ ≤ _ := sum_le_tsum _
      calc
        _ ≤ ENNReal.ofReal (Real.log A + Real.log b*n) := ENNReal.ofReal_le_ofReal hUpper
        _ = ENNReal.ofReal (Real.log A) + ENNReal.ofReal (Real.log b)*(n:ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hALog (by positivity),ENNReal.ofReal_mul hbLog.le,ENNReal.ofReal_natCast]
        _ ≤ _ := by gcongr
  have hPosFin : (∫⁻ x, ENNReal.ofReal (max 0 (Real.log (f x))) ∂ν) < ⊤ := by
    apply (lintegral_mono hMajor).trans_lt
    have hm : Measurable (fun x => ENNReal.ofReal (Real.log b) * (∑' k, s k x)) :=
      measurable_const.mul (Measurable.tsum hs)
    rw [lintegral_add_left measurable_const,lintegral_const,
      lintegral_const_mul'' _ (Measurable.tsum hs).aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνFin,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLin⟩
  have hPosIntegrable : Integrable (fun x => f x * max 0 (Real.log (f x))) σ := by
    have hMeas : Measurable (fun x => f x * max 0 (Real.log (f x))) :=
      hf.mul (measurable_const.max (Real.measurable_log.comp hf))
    refine ⟨hMeas.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_of_nonneg (mul_nonneg (h0 _) (le_max_left _ _)),ENNReal.ofReal_mul (h0 _)]
    have hMeas' : Measurable (fun x => max 0 (Real.log (f x))) :=
      measurable_const.max (Real.measurable_log.comp hf)
    have hWith := lintegral_withDensity_eq_lintegral_mul σ hf.ennreal_ofReal hMeas'.ennreal_ofReal
    exact hWith.symm ▸ hPosFin
  have hNegBound (x : X) : f x * max 0 (-Real.log (f x)) ≤ 1 := by
    rcases (h0 x).eq_or_lt with hZero | hpos
    · rw [← hZero,zero_mul]
      norm_num
    rw [mul_max_of_nonneg _ _ hpos.le,mul_zero]
    apply max_le (by norm_num)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    calc
      _ ≤ f x*((f x)⁻¹-1) := mul_le_mul_of_nonneg_left h hpos.le
      _ = 1-f x := by field_simp
      _ ≤ _ := by linarith
  have hNegIntegrable : Integrable (fun x => f x * max 0 (-Real.log (f x))) σ := by
    refine (integrable_const (μ := σ) (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (hf.mul (measurable_const.max (Real.measurable_log.comp hf).neg)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (h0 x) (le_max_left _ _))]
      exact hNegBound x
  refine (hPosIntegrable.sub hNegIntegrable).congr (ae_of_all _ fun x => ?_)
  change f x * max 0 (Real.log (f x)) - f x * max 0 (-Real.log (f x)) = _
  by_cases h : 0 ≤ Real.log (f x)
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),mul_zero,sub_zero]
  · rw [max_eq_left (le_of_not_ge h),max_eq_right (neg_nonneg.mpr (le_of_not_ge h))]
    ring

end
end ABG4
