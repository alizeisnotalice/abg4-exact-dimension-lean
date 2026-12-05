module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

namespace ABG4

open Function MeasureTheory Set
open scoped Interval

noncomputable section

/-- The primitive of a zero-mean periodic function, taken from any fixed
base point, is bounded by one period times the uniform bound. -/
theorem periodic_zero_mean_primitive_bound {f : ℝ → ℝ} {h B : ℝ} (hh : 0 < h)
    (hf : Continuous f) (hper : Periodic f h) (hzero : (∫ x in (0:ℝ)..h, f x) = 0)
    (hB : ∀ x, |f x| ≤ B) (a x : ℝ) :
    |∫ u in a..x, f u| ≤ B*h := by
  let V := fun x : ℝ ↦ ∫ u in a..x, f u
  have hV : Periodic V h := by
    intro y
    change (∫ u in a..y+h, f u) = ∫ u in a..y, f u
    rw [hper.intervalIntegral_add_eq_add a y (fun _ _ ↦ hf.intervalIntegrable _ _),
      hper.intervalIntegral_add_eq a 0, zero_add, hzero, add_zero]
  let n := ⌊(x-a)/h⌋
  let r := Int.fract ((x-a)/h)*h
  have hr : r ∈ Ico 0 h := Int.fract_div_mul_self_mem_Ico h (x-a) hh
  have hor : r + n • h = x-a := Int.fract_div_mul_self_add_zsmul_eq h (x-a) hh.ne'
  have hx : a+r+n • h = x := by linarith only [hor]
  have heq : V x = V (a+r) := hx ▸ (hV.zsmul n (a+r))
  change |V x| ≤ _
  rw [heq]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := a+r)
    (C := B) (fun u _ ↦ by simpa only [Real.norm_eq_abs] using hB u)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hr.1] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hr.2.le ((abs_nonneg (f 0)).trans (hB 0)))

/-- A weighted interval average with the remainder controlled by a single
period. No commensurability of the interval endpoints is required. -/
theorem weighted_periodic_interval_error {f w : ℝ → ℝ} {h m B M L a b : ℝ}
    (hh : 0 < h) (hab : a ≤ b)
    (hf : Continuous f) (hper : Periodic f h)
    (hmean : (∫ x in (0:ℝ)..h, f x) = h*m) (hB : ∀ x, |f x| ≤ B)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (deriv w x) x)
    (hw' : ContinuousOn (deriv w) (Icc a b))
    (hM : ∀ x ∈ Icc a b, |w x| ≤ M)
    (hL : ∀ x ∈ Icc a b, |deriv w x| ≤ L) :
    |∫ x in a..b, w x*(f x-m)| ≤ 2*B*h*(M+L*(b-a)) := by
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hm : |m| ≤ B := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := h)
      (C := B) (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hB x)
    rw [Real.norm_eq_abs, hmean, abs_mul, abs_of_pos hh, sub_zero, abs_of_pos hh, mul_comm B h] at hi
    exact le_of_mul_le_mul_left hi hh
  let g := fun x ↦ f x-m
  let V := fun x ↦ ∫ u in a..x, g u
  have hg : Continuous g := hf.sub continuous_const
  have hper' : Periodic g h := fun x ↦ by simp only [g, hper x]
  have hmean' : (∫ x in (0:ℝ)..h, g x) = 0 := by
    change (∫ x in (0:ℝ)..h, f x-m) = 0
    rw [intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) intervalIntegrable_const, hmean, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hV : ∀ x, |V x| ≤ 2*B*h := fun x ↦ periodic_zero_mean_primitive_bound hh hg hper' hmean'
    (fun x ↦ (abs_sub _ _).trans (by linarith only [hB x, hm])) a x
  have hVD (x : ℝ) : HasDerivAt V (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hw x (by rwa [uIcc_of_le hab] at hx)) (fun x _ ↦ hVD x)
    (hw'.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable a b)
  have hVa : V a = 0 := by simp [V]
  rw [show (fun x ↦ w x*(f x-m)) = fun x ↦ w x*g x from rfl, hIBP, hVa, mul_zero, sub_zero]
  have hEnd : |w b * V b| ≤ M*(2*B*h) := by
    rw [abs_mul]
    exact mul_le_mul (hM b ⟨hab,le_rfl⟩) (hV b) (abs_nonneg _)
      ((abs_nonneg _).trans (hM b ⟨hab,le_rfl⟩))
  have hInt : |∫ x in a..b, deriv w x * V x| ≤ L*(2*B*h)*(b-a) := by
    rw [← Real.norm_eq_abs]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ deriv w x * V x)
        (a := a) (b := b) (C := L*(2*B*h)) (fun x hx ↦ by
          have hx' : x ∈ Icc a b := by
            rw [uIoc_of_le hab] at hx
            exact Ioc_subset_Icc_self hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hL x hx') (hV x) (abs_nonneg _)
            ((abs_nonneg _).trans (hL x hx'))))
  calc
    _ ≤ |w b*V b| + |∫ x in a..b, deriv w x*V x| := abs_sub _ _
    _ ≤ M*(2*B*h)+L*(2*B*h)*(b-a) := add_le_add hEnd hInt
    _ = _ := by ring

/-- Average over an axis-aligned period rectangle. -/
def rectanglePeriodicMean (f : ℝ × ℝ → ℝ) (h k : ℝ) : ℝ :=
  (∫ y in (0:ℝ)..k, (∫ x in (0:ℝ)..h, f (x,y))/h)/k

theorem continuous_rectangle_integral_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ p in Icc a b ×ˢ Icc c d, f p) = ∫ y in c..d, ∫ x in a..b, f (x,y) := by
  have hi : IntegrableOn f (Icc a b ×ˢ Icc c d) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change Integrable f (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
    (Icc a b ×ˢ Icc c d)) at hi
  change (∫ p in Icc a b ×ˢ Icc c d, f p ∂(volume : Measure ℝ).prod volume) = _
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm f hi]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]

/-- Quantitative weighted average on a square for a function with horizontal
and vertical periods. The two primitives control the incomplete strips. -/
theorem weighted_periodic_square_error {f w : ℝ × ℝ → ℝ} {h k B M L a b : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hab : a ≤ b)
    (hf : Continuous f) (hw : Continuous w)
    (hperX : ∀ y, Periodic (fun x ↦ f (x,y)) h)
    (hperY : ∀ x, Periodic (fun y ↦ f (x,y)) k)
    (hB : ∀ p, |f p| ≤ B)
    (hwX : ∀ y ∈ Icc a b, ∀ x ∈ Icc a b,
      HasDerivAt (fun x ↦ w (x,y)) (deriv (fun x ↦ w (x,y)) x) x)
    (hwY : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      HasDerivAt (fun y ↦ w (x,y)) (deriv (fun y ↦ w (x,y)) y) y)
    (hcX : ∀ y ∈ Icc a b, ContinuousOn (deriv (fun x ↦ w (x,y))) (Icc a b))
    (hcY : ∀ x ∈ Icc a b, ContinuousOn (deriv (fun y ↦ w (x,y))) (Icc a b))
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |w (x,y)| ≤ M)
    (hLX : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv (fun x ↦ w (x,y)) x| ≤ L)
    (hLY : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv (fun y ↦ w (x,y)) y| ≤ L) :
    |∫ p in Icc a b ×ˢ Icc a b, w p*(f p-rectanglePeriodicMean f h k)| ≤
      2*B*(h+k)*(M+L*(b-a))*(b-a) := by
  let μ := fun y : ℝ ↦ (∫ x in (0:ℝ)..h, f (x,y))/h
  let m := rectanglePeriodicMean f h k
  let S := Icc a b ×ˢ Icc a b
  let g := fun p : ℝ × ℝ ↦ w p * (f p-μ p.2)
  let r := fun p : ℝ × ℝ ↦ w p * (μ p.2-m)
  have hμc : Continuous μ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ f (x,y)) (hf.comp continuous_swap) 0 h).div_const h
  have hμp : Periodic μ k := fun y ↦ by simp only [μ, hperY _ y]
  have hμB (y : ℝ) : |μ y| ≤ B := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ f (x,y))
      (a := 0) (b := h) (C := B) (fun u _ ↦ by simpa only [Real.norm_eq_abs] using hB (u,y))
    dsimp only [μ]
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hh] using hi
  have hm : (∫ y in (0:ℝ)..k, μ y) = k*m := by
    dsimp only [m, rectanglePeriodicMean, μ]
    field_simp
  have hgc : Continuous g := hw.mul (hf.sub (hμc.comp continuous_snd))
  have hrc : Continuous r := hw.mul ((hμc.comp continuous_snd).sub continuous_const)
  have hRect : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hiG : IntegrableOn g S := hgc.continuousOn.integrableOn_compact hRect
  have hiR : IntegrableOn r S := hrc.continuousOn.integrableOn_compact hRect
  have hEq : (fun p : ℝ × ℝ ↦ w p*(f p-m)) = g+r := by
    funext p
    change _ = w p * (f p-μ p.2) + w p * (μ p.2-m)
    ring
  have hNX (y : ℝ) (hy : y ∈ Icc a b) :
      |∫ x in a..b, g (x,y)| ≤ 2*B*h*(M+L*(b-a)) := by
    have hMean : (∫ x in (0:ℝ)..h, f (x,y)) = h*μ y := by
      dsimp only [μ]
      field_simp
    exact weighted_periodic_interval_error hh hab (hf.comp (continuous_id.prodMk continuous_const))
      (hperX y) hMean (fun x ↦ hB (x,y)) (hwX y hy) (hcX y hy)
      (fun x hx ↦ hM x hx y hy) (fun x hx ↦ hLX x hx y hy)
  have hNY (x : ℝ) (hx : x ∈ Icc a b) :
      |∫ y in a..b, r (x,y)| ≤ 2*B*k*(M+L*(b-a)) :=
    weighted_periodic_interval_error hk hab hμc hμp hm hμB (hwY x hx) (hcY x hx)
      (hM x hx) (hLY x hx)
  have hG : |∫ p in S, g p| ≤ (2*B*h*(M+L*(b-a)))*(b-a) := by
    rw [continuous_rectangle_integral_eq hgc hab hab, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y ↦ ∫ x in a..b,g (x,y))
      (a := a) (b := b) (C := 2*B*h*(M+L*(b-a))) ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    intro y hy
    rw [uIoc_of_le hab] at hy
    simpa only [Real.norm_eq_abs] using hNX y (Ioc_subset_Icc_self hy)
  have hR : |∫ p in S, r p| ≤ (2*B*k*(M+L*(b-a)))*(b-a) := by
    have hsw : MeasurePreserving Prod.swap
        (volume.restrict S) (volume.restrict S) := by
      change MeasurePreserving Prod.swap (volume.restrict (Icc a b ×ˢ Icc a b))
        (volume.restrict (Icc a b ×ˢ Icc a b))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Measure.measurePreserving_swap
    rw [← hsw.integral_comp (Homeomorph.prodComm ℝ ℝ).measurableEmbedding r]
    change |∫ p in Icc a b ×ˢ Icc a b, (r ∘ Prod.swap) p| ≤ _
    rw [continuous_rectangle_integral_eq (hrc.comp continuous_swap) hab hab, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x ↦ ∫ y in a..b,r (x,y))
      (a := a) (b := b) (C := 2*B*k*(M+L*(b-a))) ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [Real.norm_eq_abs] using hNY x (Ioc_subset_Icc_self hx)
  change |∫ p in S, w p*(f p-m)| ≤ _
  rw [hEq]
  change |∫ p in S, g p + r p| ≤ _
  rw [integral_add hiG hiR]
  calc
    _ ≤ |∫ p in S, g p|+|∫ p in S, r p| := abs_add_le _ _
    _ ≤ _ := (add_le_add hG hR).trans_eq (by ring)

/-- Smooth weights need only an ambient first-derivative bound on the square. -/
theorem weighted_periodic_square_error_of_contDiff {f w : ℝ × ℝ → ℝ} {h k B M L a b : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hab : a ≤ b)
    (hf : Continuous f) (hw : ContDiff ℝ 1 w)
    (hperX : ∀ y, Periodic (fun x ↦ f (x,y)) h)
    (hperY : ∀ x, Periodic (fun y ↦ f (x,y)) k)
    (hB : ∀ p, |f p| ≤ B)
    (hM : ∀ p ∈ Icc a b ×ˢ Icc a b, |w p| ≤ M)
    (hL : ∀ p ∈ Icc a b ×ˢ Icc a b, ‖fderiv ℝ w p‖ ≤ L) :
    |∫ p in Icc a b ×ˢ Icc a b, w p*(f p-rectanglePeriodicMean f h k)| ≤
      2*B*(h+k)*(M+L*(b-a))*(b-a) := by
  have hW := hw.differentiable (by norm_num)
  have hx (x y : ℝ) : HasDerivAt (fun u ↦ w (u,y)) (fderiv ℝ w (x,y) (1,0)) x := by
    exact (hW (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hy (x y : ℝ) : HasDerivAt (fun v ↦ w (x,v)) (fderiv ℝ w (x,y) (0,1)) y := by
    exact (hW (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hx' (x y : ℝ) : deriv (fun u ↦ w (u,y)) x = fderiv ℝ w (x,y) (1,0) := (hx x y).deriv
  have hy' (x y : ℝ) : deriv (fun v ↦ w (x,v)) y = fderiv ℝ w (x,y) (0,1) := (hy x y).deriv
  refine weighted_periodic_square_error hh hk hab hf hw.continuous hperX hperY hB
    (fun y _ x _ ↦ hx' x y ▸ hx x y) (fun x _ y _ ↦ hy' x y ▸ hy x y) ?_ ?_
    (fun x hx y hy ↦ hM (x,y) ⟨hx,hy⟩) ?_ ?_
  · intro y _
    rw [show deriv (fun u ↦ w (u,y)) = (fun x ↦ fderiv ℝ w (x,y) (1,0)) from
      funext (fun x ↦ hx' x y)]
    exact ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
      |>.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro x _
    rw [show deriv (fun v ↦ w (x,v)) = (fun y ↦ fderiv ℝ w (x,y) (0,1)) from
      funext (hy' x)]
    exact ((hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
      |>.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro x hxa y hya
    rw [hx', ← Real.norm_eq_abs]
    have h := (fderiv ℝ w (x,y)).le_opNorm (1,0)
    norm_num [Prod.norm_def] at h
    exact h.trans (hL (x,y) ⟨hxa,hya⟩)
  · intro x hxa y hya
    rw [hy', ← Real.norm_eq_abs]
    have h := (fderiv ℝ w (x,y)).le_opNorm (0,1)
    norm_num [Prod.norm_def] at h
    exact h.trans (hL (x,y) ⟨hxa,hya⟩)

#print axioms weighted_periodic_square_error_of_contDiff

#print axioms weighted_periodic_square_error

#print axioms periodic_zero_mean_primitive_bound
#print axioms weighted_periodic_interval_error

end

end ABG4
