module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

@[expose] public section

namespace ABG4
open Set MeasureTheory intervalIntegral
open scoped Interval

private def peano0 (a x : ℝ) := (a - x)^4 - 2 * a^2 * (a - x)^2
private def peano1 (a x : ℝ) := -4 * (a - x)^3 + 4 * a^2 * (a - x)
private def peano2 (a x : ℝ) := 12 * (a - x)^2 - 4 * a^2
private def peano3 (a x : ℝ) := -24 * (a - x)
private noncomputable def peanoPrimitive (a x : ℝ) := (a - x)^5 / 5 - 2 * a^2 * (a - x)^3 / 3

private theorem peanoDerivs (a x : ℝ) :
    HasDerivAt (peano0 a) (peano1 a x) x ∧
    HasDerivAt (peano1 a) (peano2 a x) x ∧
    HasDerivAt (peano2 a) (peano3 a x) x ∧
    HasDerivAt (peano3 a) 24 x ∧
    HasDerivAt (peanoPrimitive a) (-peano0 a x) x := by
  have h : HasDerivAt (fun t : ℝ => a - t) (-1) x := by
    convert (hasDerivAt_const x a).sub (hasDerivAt_id x) using 1
    · rfl
    · norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert (h.pow 4).sub ((h.pow 2).const_mul (2*a^2)) using 1
    · rfl
    · simp [peano1]; ring
  · convert ((h.pow 3).const_mul (-4)).add (h.const_mul (4*a^2)) using 1
    · rfl
    · simp [peano2]; ring
  · convert ((h.pow 2).const_mul 12).sub (hasDerivAt_const x (4*a^2)) using 1
    · rfl
    · simp [peano3]; ring
  · convert h.const_mul (-24) using 1
    · rfl
    · norm_num
  · convert ((h.pow 5).div_const 5).sub (((h.pow 3).const_mul (2*a^2)).div_const 3)
      using 1
    · rfl
    · simp [peano0]; ring

private theorem peanoParts (a : ℝ) {u u' v v' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (cu' : Continuous u') (cv' : Continuous v') :
    (∫ x in 0..a, u x * v' x) = u a * v a - u 0 * v 0 - (∫ x in 0..a, u' x * v x) :=
  integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_iff_continuousAt.2 fun x => (hu x).continuousAt).continuousOn
    (continuous_iff_continuousAt.2 fun x => (hv x).continuousAt).continuousOn
    (fun x _ => hu x) (fun x _ => hv x)
    (cu'.intervalIntegrable _ _) (cv'.intervalIntegrable _ _)

/-- Corrected single-cell midpoint estimate on the positive half of an even jet. -/
theorem correctedEvenMidpointAbs {a M : ℝ} (ha : 0 < a)
    {g g₁ g₂ g₃ g₄ : ℝ → ℝ}
    (d₀ : ∀ x, HasDerivAt g (g₁ x) x) (d₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (d₂ : ∀ x, HasDerivAt g₂ (g₃ x) x) (d₃ : ∀ x, HasDerivAt g₃ (g₄ x) x)
    (c₄ : Continuous g₄) (h₁ : g₁ 0 = 0) (h₃ : g₃ 0 = 0)
    (hM : ∀ x ∈ Icc 0 a, |g₄ x| ≤ M) :
    |(∫ x in 0..a, g x) / (2*a) - g 0 / 2 - a / 12 * g₁ a| ≤ 7 * a^4 * M / 720 := by
  have c₁ : Continuous g₁ := continuous_iff_continuousAt.2 fun x => (d₁ x).continuousAt
  have c₂ : Continuous g₂ := continuous_iff_continuousAt.2 fun x => (d₂ x).continuousAt
  have c₃ : Continuous g₃ := continuous_iff_continuousAt.2 fun x => (d₃ x).continuousAt
  have p₁ : Continuous (peano1 a) := by unfold peano1; fun_prop
  have p₂ : Continuous (peano2 a) := by unfold peano2; fun_prop
  have p₃ : Continuous (peano3 a) := by unfold peano3; fun_prop
  have p₀ : Continuous (peano0 a) := by unfold peano0; fun_prop
  have parts₀ := peanoParts a (fun x => (peanoDerivs a x).1) d₃ p₁ c₄
  have parts₁ := peanoParts a (fun x => (peanoDerivs a x).2.1) d₂ p₂ c₃
  have parts₂ := peanoParts a (fun x => (peanoDerivs a x).2.2.1) d₁ p₃ c₂
  have parts₃ := peanoParts a (fun x => (peanoDerivs a x).2.2.2.1) d₀ continuous_const c₁
  have identity :
      (∫ x in 0..a, peano0 a x * g₄ x) =
        ((∫ x in 0..a, g x) / (2*a) - g 0 / 2 - a / 12 * g₁ a) * (48*a) := by
    rw [parts₀, parts₁, parts₂, parts₃, intervalIntegral.integral_const_mul, h₁, h₃]
    simp [peano0, peano1, peano2, peano3]
    field_simp
    ring
  have pneg : ∀ x ∈ Icc 0 a, peano0 a x ≤ 0 := by
    intro x hx
    have hax : 0 ≤ a-x := sub_nonneg.mpr hx.2
    have hsq : (a-x)^2 ≤ a^2 := by nlinarith [mul_nonneg hx.1 hax, sq_nonneg x]
    have h : (a-x)^2 - 2*a^2 ≤ 0 := by linarith [sq_nonneg a]
    unfold peano0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a-x)) h]
  have mass : (∫ x in 0..a, -peano0 a x) = 7*a^5/15 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => (peanoDerivs a x).2.2.2.2)
      ((p₀.neg).intervalIntegrable _ _)]
    simp [peanoPrimitive]
    ring
  have mono : (∫ x in 0..a, |peano0 a x * g₄ x|) ≤ ∫ x in 0..a, M * (-peano0 a x) := by
    apply integral_mono_on ha.le ((p₀.mul c₄).abs.intervalIntegrable _ _)
      ((continuous_const.mul p₀.neg).intervalIntegrable _ _)
    intro x hx
    change |peano0 a x * g₄ x| ≤ M * (-peano0 a x)
    rw [abs_mul, abs_of_nonpos (pneg x hx), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x hx) (neg_nonneg.mpr (pneg x hx))
  rw [intervalIntegral.integral_const_mul, mass] at mono
  have h := (abs_integral_le_integral_abs (f := fun x => peano0 a x * g₄ x) ha.le).trans mono
  rw [identity, abs_mul, abs_of_pos (show 0 < 48*a by positivity)] at h
  have rhs : (7*a^4*M/720)*(48*a) = M*(7*a^5/15) := by ring
  rw [← rhs] at h
  exact le_of_mul_le_mul_right h (by positivity)

private theorem reflectDeriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (fun t => f (-t)) (-(f' (-x))) x := by
  convert (h (-x)).comp x (hasDerivAt_neg' (x := x)) using 1
  · rfl
  · simp

/-- The endpoint derivative correction telescopes across equally sized cells. -/
theorem correctedMidpointAbs {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ x ∈ Icc (-a) a, |iteratedDeriv 4 f x| ≤ M) :
    |(∫ x in (-a)..a, f x) / (2*a) - f 0 - a / 12 * (deriv f a - deriv f (-a))| ≤
      7 * a^4 * M / 360 := by
  have jet (i : ℕ) (hi : i < 4) (x : ℝ) :
      HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  let g (x : ℝ) := f x + f (-x)
  let g₁ (x : ℝ) := deriv f x - deriv f (-x)
  let g₂ (x : ℝ) := iteratedDeriv 2 f x + iteratedDeriv 2 f (-x)
  let g₃ (x : ℝ) := iteratedDeriv 3 f x - iteratedDeriv 3 f (-x)
  let g₄ (x : ℝ) := iteratedDeriv 4 f x + iteratedDeriv 4 f (-x)
  have f₁ (x : ℝ) : HasDerivAt f (deriv f x) x := by simpa using jet 0 (by decide) x
  have f₂ (x : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    simpa using jet 1 (by decide) x
  have d₀ (x : ℝ) : HasDerivAt g (g₁ x) x := by
    convert (f₁ x).add (reflectDeriv f₁ x) using 1
  have d₁ (x : ℝ) : HasDerivAt g₁ (g₂ x) x := by
    convert (f₂ x).sub (reflectDeriv f₂ x) using 1
    simp [g₂]
  have d₂ (x : ℝ) : HasDerivAt g₂ (g₃ x) x := by
    convert (jet 2 (by decide) x).add (reflectDeriv (jet 2 (by decide)) x) using 1
  have d₃ (x : ℝ) : HasDerivAt g₃ (g₄ x) x := by
    convert (jet 3 (by decide) x).sub (reflectDeriv (jet 3 (by decide)) x) using 1
    simp [g₄]
  have cf₄ := hf.continuous_iteratedDeriv 4 (by norm_num)
  have cg₄ : Continuous g₄ := cf₄.add (cf₄.comp continuous_neg)
  have bound (x : ℝ) (hx : x ∈ Icc 0 a) : |g₄ x| ≤ 2*M := by
    have hplus := hM x ⟨by linarith [hx.1], hx.2⟩
    have hminus := hM (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    unfold g₄
    linarith [abs_add_le (iteratedDeriv 4 f x) (iteratedDeriv 4 f (-x))]
  have h := correctedEvenMidpointAbs ha d₀ d₁ d₂ d₃ cg₄
    (by simp [g₁]) (by simp [g₃]) bound
  have integral_even : (∫ x in 0..a, g x) = ∫ x in (-a)..a, f x := by
    have cfneg : Continuous (fun x : ℝ => f (-x)) := hf.continuous.comp continuous_neg
    unfold g
    rw [intervalIntegral.integral_add (hf.continuous.intervalIntegrable _ _)
      (cfneg.intervalIntegrable _ _), integral_comp_neg, neg_zero,
      add_comm, integral_add_adjacent_intervals (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.intervalIntegrable _ _)]
  rw [integral_even] at h
  have hzero : g 0 / 2 = f 0 := by simp [g]
  rw [hzero] at h
  change |_ - _ - _ * (deriv f a - deriv f (-a))| ≤ _ at h
  convert h using 1
  ring

/-- A period divided into equal cells. The result is scaled by one cell length,
so dividing both sides by the number of cells gives the normalized period bound. -/
theorem periodicMidpointAbs {a b : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {n : ℕ} (hd : deriv f (b + 2*a*n) = deriv f b) (M : ℕ → ℝ)
    (hM : ∀ i < n, ∀ x ∈ Icc (b + 2*a*i) (b + 2*a*(i+1 : ℕ)),
      |iteratedDeriv 4 f x| ≤ M i) :
    |(∫ x in b..(b + 2*a*n), f x) / (2*a) - ∑ i ∈ Finset.range n, f (b + 2*a*i + a)| ≤
      (7 * a^4 / 360) * ∑ i ∈ Finset.range n, M i := by
  let p (i : ℕ) := b + 2*a*i
  let err (i : ℕ) := (∫ x in p i..p (i+1), f x) / (2*a) - f (p i + a) -
    a / 12 * (deriv f (p (i+1)) - deriv f (p i))
  have one (i : ℕ) (hi : i < n) : |err i| ≤ (7*a^4/360)*(M i) := by
    let c := p i + a
    have left : -a + c = p i := by dsimp [c]; ring
    have right : a + c = p (i+1) := by dsimp [c,p]; push_cast; ring
    have hc : ContDiff ℝ 4 (fun x => f (x+c)) := hf.comp (contDiff_id.add contDiff_const)
    have hMc (x : ℝ) (hx : x ∈ Icc (-a) a) :
        |iteratedDeriv 4 (fun x => f (x+c)) x| ≤ M i := by
      rw [iteratedDeriv_comp_add_const]
      apply hM i hi (x+c)
      change x+c ∈ Icc (p i) (p (i+1))
      rw [← left, ← right]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := correctedMidpointAbs ha hc hMc
    rw [integral_comp_add_right, deriv_comp_add_const, deriv_comp_add_const, left, right, zero_add] at h
    unfold err
    simpa only [div_mul_eq_mul_div] using h
  have integrals (m : ℕ) :
      (∑ i ∈ Finset.range m, ∫ x in p i..p (i+1), f x) = ∫ x in b..p m, f x := by
    induction m with
    | zero => simp [p]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, integral_add_adjacent_intervals
          (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)]
  have endpoint : deriv f (p n) = deriv f (p 0) := by simpa [p] using hd
  have telescope (m : ℕ) : (∑ i ∈ Finset.range m, (deriv f (p (i+1)) - deriv f (p i))) =
      deriv f (p m) - deriv f (p 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have total : (∑ i ∈ Finset.range n, err i) =
      (∫ x in b..p n, f x) / (2*a) - ∑ i ∈ Finset.range n, f (p i + a) := by
    simp only [Finset.sum_sub_distrib] at telescope
    simp only [err, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [integrals, telescope, endpoint, sub_self, mul_zero, sub_zero]
  have h := (Finset.abs_sum_le_sum_abs err (Finset.range n)).trans
    (Finset.sum_le_sum fun i hi => one i (Finset.mem_range.mp hi))
  rw [total, ← Finset.mul_sum] at h
  exact h

end ABG4
