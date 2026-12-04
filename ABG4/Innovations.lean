module

public import ABG4.Martingale
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace ABG4
set_option autoImplicit false
open MeasureTheory Filter Finset
open scoped Topology

/-- Conditional centering of each individual increment implies the required
martingale property for the harmonically weighted martingale transform. -/
theorem weighted_martingale_of_condExp_zero {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m) (D : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (D k))
    (hint : ∀ k, Integrable (D k) μ)
    (hzero : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun n ω => harmonicSum (fun j => D j ω) n) ℱ μ := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    have H : StronglyMeasurable[ℱ n] (∑ k ∈ range n, fun ω => D k ω/((k:ℝ)+1)) :=
      Finset.stronglyMeasurable_sum _ fun k hk => by
        convert ((had k).mono (ℱ.mono (Finset.mem_range.mp hk))).mul
            (stronglyMeasurable_const (b := ((k:ℝ)+1)⁻¹)) using 1
        ext ω
        simp [div_eq_mul_inv]
    convert H using 1
    ext ω
    simp [harmonicSum, Finset.sum_apply]
  · intro n
    unfold harmonicSum
    apply integrable_finsetSum
    intro k _
    exact (hint k).div_const _
  · intro k
    have d : (fun ω => harmonicSum (fun j => D j ω) (k+1)) -
        (fun ω => harmonicSum (fun j => D j ω) k) = ((k:ℝ)+1)⁻¹ • D k := by
      ext ω
      simp [harmonicSum, sum_range_succ, smul_eq_mul, div_eq_inv_mul]
    rw [d]
    exact (condExp_smul _ _ _).trans (by
      filter_upwards [hzero k] with ω hω
      simp [Pi.smul_apply, hω])

/-- Per-block centering and a uniform L² bound for the weighted sums imply the
strong law. Its martingale property is derived from the actual filtration. -/
theorem strong_law_of_centered_blocks {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (D : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (D k)) (hint : ∀ k, Integrable (D k) μ)
    (hzero : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0)
    (variance : (⨆ n, eLpNorm (fun ω => harmonicSum (fun j => D j ω) n) 2 μ) < ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, D k ω)/(n:ℝ)) atTop (𝓝 0) := by
  apply centered_strong_law ℱ D (weighted_martingale_of_condExp_zero ℱ D had hint hzero)
  exact lt_of_le_of_lt (iSup_mono fun n =>
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)) variance

/-- Bounded second moments of the individual centered blocks suffice. No
boundedness hypothesis on their partial sums is needed. -/
theorem block_martingale_strong_law {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (D : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (D k)) (hLp : ∀ k, MemLp (D k) 2 μ)
    (hzero : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0) {V : ℝ} (hV : 0 ≤ V)
    (variance : ∀ k, ∫ ω, (D k ω)^2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, D k ω)/(n:ℝ)) atTop (𝓝 0) := by
  let S (n : ℕ) (ω : Ω) := harmonicSum (fun j => D j ω) n
  have hint (n : ℕ) : Integrable (D n) μ := (hLp n).integrable (by norm_num)
  have hm : Martingale S ℱ μ := weighted_martingale_of_condExp_zero ℱ D had hint hzero
  have sLp (n : ℕ) : MemLp (S n) 2 μ := by
    apply memLp_finsetSum
    intro k _
    simpa [div_eq_inv_mul] using (hLp k).const_mul ((k:ℝ)+1)⁻¹
  have cross (n : ℕ) : ∫ ω, S n ω * D n ω ∂μ = 0 := by
    let f := S n * D n
    have H := condExp_mul_of_stronglyMeasurable_left (hm.stronglyAdapted n)
      ((sLp n).integrable_mul (hLp n)) (hint n)
    have hz : μ[f | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [H,hzero n] with ω h₁ h₂
      simpa [f, Pi.mul_apply, h₂] using h₁
    change (∫ ω, f ω ∂μ) = 0
    rw [← integral_condExp (ℱ.le n), integral_congr_ae hz]
    simp
  have step (n : ℕ) : (∫ ω, (S (n+1) ω)^2 ∂μ) =
      (∫ ω, (S n ω)^2 ∂μ) + (∫ ω, (D n ω)^2 ∂μ) / ((n:ℝ)+1)^2 := by
    let a := (n:ℝ)+1
    have heq (ω : Ω) : (S (n+1) ω)^2 = (S n ω)^2+(2/a)*(S n ω*D n ω)+(D n ω)^2/a^2 := by
      have h : S (n+1) ω = S n ω + D n ω/a := by simp [S, a, harmonicSum, sum_range_succ]
      rw [h]
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    simp_rw [heq]
    have hc := ((sLp n).integrable_mul (hLp n)).const_mul (2/a)
    have hc' : Integrable (fun ω => (2/a)*(S n ω*D n ω)) μ := by simpa using hc
    have hab : Integrable (fun ω => (S n ω)^2+(2/a)*(S n ω*D n ω)) μ := by
      simpa [Pi.add_def] using (sLp n).integrable_sq.add hc'
    rw [integral_add hab ((hLp n).integrable_sq.div_const (a^2)),
      integral_add (sLp n).integrable_sq hc', integral_const_mul, cross, mul_zero, add_zero, integral_div]
  have energy (n : ℕ) : (∫ ω, (S n ω)^2 ∂μ) ≤ 2*V*(1-1/((n:ℝ)+1)) := by
    induction n with
    | zero => simp [S, harmonicSum]
    | succ n ih =>
      rw [step, Nat.cast_succ]
      apply (add_le_add ih (div_le_div_of_nonneg_right (variance n) (by positivity))).trans
      field_simp
      nlinarith [mul_nonneg hV (Nat.cast_nonneg (α := ℝ) n)]
  apply centered_strong_law ℱ D hm
  apply lt_of_le_of_lt (b := ENNReal.ofReal (1+2*V)) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro n
  change eLpNorm (S n) 1 μ ≤ _
  have hI := hm.integrable n
  rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hI]
  apply ENNReal.ofReal_le_ofReal
  have dom : (∫ ω, ‖S n ω‖ ∂μ) ≤ ∫ ω, 1+(S n ω)^2 ∂μ := by
    apply integral_mono hI.norm ((integrable_const _).add (sLp n).integrable_sq)
    intro ω
    change ‖S n ω‖ ≤ 1+(S n ω)^2
    rw [Real.norm_eq_abs]
    cases abs_cases (S n ω) with
    | inl h => rw [h.1]; nlinarith [sq_nonneg (S n ω-1/2)]
    | inr h => rw [h.1]; nlinarith [sq_nonneg (S n ω+1/2)]
  rw [integral_add (integrable_const _) (sLp n).integrable_sq, integral_const] at dom
  simp at dom
  refine dom.trans (add_le_add le_rfl ((energy n).trans ?_))
  have H : 0 ≤ 1/((n:ℝ)+1) := by positivity
  nlinarith [mul_nonneg hV H]

/-- Strong law for the innovations of a nonstationary conditional block
process. All hypotheses concern the original block variables. -/
theorem conditional_block_strong_law {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (had : ∀ k, StronglyMeasurable[ℱ (k+1)] (X k)) (hXp : ∀ k, MemLp (X k) 2 μ)
    {V : ℝ} (hV : 0 ≤ V) (variance : ∀ k, ∫ ω, (X k ω)^2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (∑ k ∈ range n, (X k ω - (μ[X k | ℱ k]) ω))/(n:ℝ)) atTop (𝓝 0) := by
  let M (k : ℕ) := μ[X k | ℱ k]
  let D (k : ℕ) := X k-M k
  have hMp (k : ℕ) : MemLp (M k) 2 μ := (hXp k).condExp (by norm_num)
  have hDp (k : ℕ) : MemLp (D k) 2 μ := (hXp k).sub (hMp k)
  have mAd (k : ℕ) : StronglyMeasurable[ℱ k] (M k) := stronglyMeasurable_condExp
  have hMd (k : ℕ) : μ[D k | ℱ k] =ᵐ[μ] 0 := by
    have hm : μ[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le _) (mAd _) (hMp k |>.integrable (by norm_num))
    have H := condExp_sub (hXp k |>.integrable (by norm_num)) (hMp k |>.integrable (by norm_num)) (ℱ k)
    change μ[X k - M k | ℱ k] =ᵐ[μ] 0
    change _ =ᵐ[μ] M k - μ[M k | ℱ k] at H
    simpa only [hm, sub_self] using H
  have da (k : ℕ) : StronglyMeasurable[ℱ (k+1)] (D k) :=
    (had k).sub ((mAd k).mono (ℱ.mono (Nat.le_succ k)))
  suffices hv : ∀ k, ∫ ω, D k ω ^ 2 ∂μ ≤ V by
    simpa [D, M, Pi.sub_apply] using block_martingale_strong_law ℱ D da hDp hMd hV hv
  intro k
  have cross : ∫ ω, M k ω * D k ω ∂μ = 0 := by
    have H := condExp_mul_of_stronglyMeasurable_left (mAd k) ((hMp k).integrable_mul (hDp k))
      ((hDp k).integrable (by norm_num))
    have H' : μ[M k * D k | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [H,hMd k] with ω h₁ h₂
      simpa [Pi.mul_apply,h₂] using h₁
    change (∫ ω, (M k*D k) ω ∂μ) = 0
    rw [← integral_condExp (ℱ.le k), integral_congr_ae H']
    simp
  have heq (ω : Ω) : (X k ω)^2 = (D k ω)^2+2*(M k ω*D k ω)+(M k ω)^2 := by
    simp only [D, Pi.sub_apply]
    ring
  have hc : Integrable (fun ω => 2*(M k ω*D k ω)) μ := by
    simpa using ((hMp k).integrable_mul (hDp k)).const_mul 2
  have hab : Integrable (fun ω => (D k ω)^2+2*(M k ω*D k ω)) μ := by
    simpa [Pi.add_def] using (hDp k).integrable_sq.add hc
  have hv := variance k
  simp_rw [heq] at hv
  rw [integral_add hab (hMp k).integrable_sq, integral_add (hDp k).integrable_sq hc,
    integral_const_mul, cross, mul_zero, add_zero] at hv
  linarith [integral_nonneg (μ := μ) (f := fun ω => (M k ω)^2) (fun ω => sq_nonneg _)]

end ABG4
