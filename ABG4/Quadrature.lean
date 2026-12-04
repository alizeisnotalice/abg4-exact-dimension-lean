module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic
public import ABG4.Certificate

@[expose] public section

namespace ABG4
open Set MeasureTheory intervalIntegral
open scoped Interval

/-- The one-dimensional midpoint upper error used in each phase coordinate.
The signed remainder has the sharp coefficient 1/6 for a halfwidth a. -/
theorem midpoint_upper {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ x ∈ Icc (-a) a, iteratedDeriv 2 f x ≤ M) :
    (∫ x in (-a)..a, f x)/(2*a) ≤ f 0 + M*a^2/6 := by
  have ma : -a ≤ a := by linarith
  have hpoint (x : ℝ) (hx : x ∈ Icc (-a) a) :
      f x ≤ f 0 + deriv f 0*x + (M/2)*x^2 := by
    by_cases hz : 0 = x
    · subst x
      simp
    have hd := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hz hf.contDiffOn
    obtain ⟨y,hy,H⟩ := hd
    have he : y ∈ Icc (-a) a := by
      have hy' : y ∈ uIcc 0 x := Ioo_subset_Icc_self hy
      exact (uIcc_subset_Icc (by constructor <;> linarith) hx) hy'
    have d : derivWithin f (uIcc 0 x) 0 = deriv f 0 :=
      (hf.differentiable (by norm_num)).differentiableAt.derivWithin
        (uniqueDiffOn_uIcc hz _ left_mem_uIcc)
    norm_num [taylorWithinEval_succ, iteratedDerivWithin_one, d] at H
    have hm := mul_le_mul_of_nonneg_right (hM y he) (sq_nonneg x)
    linarith [H, mul_comm (deriv f 0) x]
  have hpoly : Continuous (fun x : ℝ => f 0 + deriv f 0*x + (M/2)*x^2) := by fun_prop
  have hI := integral_mono_on (μ := volume) ma (hf.continuous.intervalIntegrable _ _)
    (hpoly.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow] at hI
  · apply (div_le_iff₀ (by positivity)).2
    norm_num [smul_eq_mul] at hI
    linarith [hI]
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- The iterated midpoint enclosure on a square uses the sum of the two
pure second-derivative upper bounds, with no mixed derivative hypothesis. -/
theorem square_midpoint_upper {a Mx My : ℝ} (ha : 0 < a) (f : ℝ → ℝ → ℝ)
    (hx : ∀ y ∈ Icc (-a) a, ContDiff ℝ 2 (f y))
    (hxx : ∀ y ∈ Icc (-a) a, ∀ x ∈ Icc (-a) a, iteratedDeriv 2 (f y) x ≤ Mx)
    (hy : ContDiff ℝ 2 (fun y => f y 0))
    (hyy : ∀ y ∈ Icc (-a) a, iteratedDeriv 2 (fun u => f u 0) y ≤ My)
    (hint : IntervalIntegrable (fun y => (∫ x in (-a)..a, f y x)/(2*a)) volume (-a) a) :
    (∫ y in (-a)..a, (∫ x in (-a)..a, f y x)/(2*a))/(2*a) ≤
      f 0 0 + (Mx+My)*a^2/6 := by
  have pos : 0 < 2*a := by positivity
  have F := midpoint_upper ha hy hyy
  have hcont : Continuous (fun y => f y 0 + Mx*a^2/6) := hy.continuous.add continuous_const
  have h := intervalIntegral.integral_mono_on (show -a ≤ a by linarith) hint
    (hcont.intervalIntegrable _ _) (fun y hy' => midpoint_upper ha (hx y hy') (hxx y hy'))
  rw [intervalIntegral.integral_add (hy.continuous.intervalIntegrable _ _)
    , intervalIntegral.integral_const] at h
  · apply (div_le_iff₀ pos).2
    have hF := (div_le_iff₀ pos).1 F
    simp only [smul_eq_mul] at h
    linarith
  · exact continuous_const.intervalIntegrable _ _

/-- Validation of the signed mean once the complete grid provides its midpoint
and error enclosure. This transfers the directed dyadic records to real bounds. -/
theorem entropy_of_grid {integral midpoint err : ℝ}
    (hgrid : integral ≤ midpoint + err)
    (hm : midpoint ≤ (Certificate.midpointUpper : ℝ))
    (he : err ≤ (Certificate.quadratureError : ℝ)) :
    integral < -(3549/1000000 : ℝ) := by
  have h := Certificate.midpoint_with_remainder
  have h' : (Certificate.midpointUpper : ℝ) + (Certificate.quadratureError : ℝ) <
      -(Certificate.periodGain : ℝ) := by exact_mod_cast h
  have id : (Certificate.periodGain : ℝ) = 3549 / 1000000 := by norm_num [Certificate.periodGain]
  rw [id] at h'
  linarith

end ABG4
