module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory
open scoped BigOperators

variable {X ι : Type*} [Fintype ι]

/-- Squared energy density of the gradient coordinates. -/
def rellichEnergy (a : ι → X → ℝ) (x : X) : ℝ :=
  ∑ i, a i x ^ 2

/-- Bulk density of the vertical Rellich identity, with vertical index `j`. -/
def rellichBulk (j : ι) (a b : ι → X → ℝ) (ψ f : X → ℝ) (x : X) : ℝ :=
  b j x * rellichEnergy a x - 2 * a j x * (∑ i, a i x * b i x) -
    2 * ψ x * a j x * f x

private theorem rellichEnergy_nonneg (a : ι → X → ℝ) (x : X) :
    0 ≤ rellichEnergy a x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i x)

private theorem sq_le_rellichEnergy (j : ι) (a : ι → X → ℝ) (x : X) :
    a j x ^ 2 ≤ rellichEnergy a x := by
  classical
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (a i x)) (Finset.mem_univ j)

private theorem abs_le_sqrt_rellichEnergy (j : ι) (a : ι → X → ℝ) (x : X) :
    |a j x| ≤ Real.sqrt (rellichEnergy a x) := by
  rw [Real.le_sqrt (abs_nonneg _) (rellichEnergy_nonneg a x), sq_abs]
  exact sq_le_rellichEnergy j a x

/-- Pointwise bound for the bulk density by the energy density and forcing product. -/
theorem abs_rellichBulk_le (j : ι) (a b : ι → X → ℝ) (ψ f : X → ℝ)
    (x : X) {K : ℝ} (hψ₀ : 0 ≤ ψ x) (hψ₁ : ψ x ≤ 1)
    (hb : Real.sqrt (rellichEnergy b x) ≤ K) :
    |rellichBulk j a b ψ f x| ≤
      3 * K * rellichEnergy a x + 2 * (|a j x| * |f x|) := by
  have hq := rellichEnergy_nonneg a x
  have haj := abs_le_sqrt_rellichEnergy j a x
  have hbj := (abs_le_sqrt_rellichEnergy j b x).trans hb
  have hdot : |∑ i, a i x * b i x| ≤ Real.sqrt (rellichEnergy a x) * K := by
    refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans hb))).mp ?_
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ a i x) (fun i ↦ b i x)
    change (∑ i, a i x * b i x) ^ 2 ≤ rellichEnergy a x * rellichEnergy b x at hcs
    have hbsq := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hb)).mpr hb
    rw [Real.sq_sqrt (rellichEnergy_nonneg b x)] at hbsq
    rw [mul_pow, Real.sq_sqrt hq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hbsq hq)
  have hfirst : |b j x * rellichEnergy a x| ≤ K * rellichEnergy a x := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right hbj hq
  have hsecond : |2 * a j x * (∑ i, a i x * b i x)| ≤ 2 * K * rellichEnergy a x := by
    have hprod := mul_le_mul haj hdot (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [show Real.sqrt (rellichEnergy a x) * (Real.sqrt (rellichEnergy a x) * K) =
        K * rellichEnergy a x by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hq, mul_comm]] at hprod
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_eq (by ring)
  have hthird : |2 * ψ x * a j x * f x| ≤ 2 * (|a j x| * |f x|) := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hψ₀]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (by linarith : 2 * ψ x ≤ 2) (mul_nonneg (abs_nonneg (a j x)) (abs_nonneg (f x)))
  unfold rellichBulk
  calc
    _ ≤ |b j x * rellichEnergy a x - 2 * a j x * (∑ i, a i x * b i x)| +
        |2 * ψ x * a j x * f x| := abs_sub _ _
    _ ≤ (|b j x * rellichEnergy a x| + |2 * a j x * (∑ i, a i x * b i x)|) +
        |2 * ψ x * a j x * f x| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by linarith

variable [MeasurableSpace X]

/-- The integrated bulk bound under squared energy and forcing budgets. -/
theorem rellichBulk_integrable_and_abs_integral_le {μ : Measure X}
    (j : ι) (a b : ι → X → ℝ) (ψ f : X → ℝ) {K W F : ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) μ)
    (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hψ : AEStronglyMeasurable ψ μ)
    (hf : AEStronglyMeasurable f μ)
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hψbounds : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hbbound : ∀ᵐ x ∂μ, Real.sqrt (rellichEnergy b x) ≤ K)
    (hqInt : Integrable (rellichEnergy a) μ)
    (hfInt : Integrable (fun x ↦ f x ^ 2) μ)
    (hqBudget : (∫ x, rellichEnergy a x ∂μ) ≤ W)
    (hfBudget : (∫ x, f x ^ 2 ∂μ) ≤ F ^ 2) :
    Integrable (rellichBulk j a b ψ f) μ ∧
      |∫ x, rellichBulk j a b ψ f x ∂μ| ≤ 3 * K * W + 2 * Real.sqrt W * F := by
  have hajInt : Integrable (fun x ↦ |a j x| ^ 2) μ := by
    refine hqInt.mono_nonneg (by fun_prop) (Eventually.of_forall fun x ↦ by positivity) ?_
    exact Eventually.of_forall fun x ↦ by simpa only [sq_abs] using sq_le_rellichEnergy j a x
  have habsFInt : Integrable (fun x ↦ |f x| ^ 2) μ := by simpa only [sq_abs] using hfInt
  have hajLp : MemLp (fun x ↦ |a j x|) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hajInt
  have hfLp : MemLp (fun x ↦ |f x|) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr habsFInt
  have hmulInt : Integrable (fun x ↦ |a j x| * |f x|) μ :=
    hajLp.integrable_mul hfLp
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hajBudget : (∫ x, |a j x| ^ 2 ∂μ) ≤ W :=
    (integral_mono hajInt hqInt fun x ↦ by
      simpa only [sq_abs] using sq_le_rellichEnergy j a x).trans hqBudget
  have hmulBudget : (∫ x, |a j x| * |f x| ∂μ) ≤ Real.sqrt W * F := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun x ↦ abs_nonneg (a j x))
      (Eventually.of_forall fun x ↦ abs_nonneg (f x))
      (by simpa using hajLp) (by simpa using hfLp)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs] at hcs
    have hajSqrt : Real.sqrt (∫ x, a j x ^ 2 ∂μ) ≤ Real.sqrt W :=
      Real.sqrt_le_sqrt (by simpa only [sq_abs] using hajBudget)
    have hfSqrt : Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ F := by
      simpa only [Real.sqrt_sq hF] using Real.sqrt_le_sqrt hfBudget
    exact hcs.trans (mul_le_mul hajSqrt hfSqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hdot : AEStronglyMeasurable (fun x ↦ ∑ i, a i x * b i x) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ (ha i).mul (hb i)
  have hbulkMeas : AEStronglyMeasurable (rellichBulk j a b ψ f) μ := by
    have hqMeas := hqInt.aestronglyMeasurable
    unfold rellichBulk
    fun_prop
  have hdomInt : Integrable
      (fun x ↦ 3 * K * rellichEnergy a x + 2 * (|a j x| * |f x|)) μ :=
    (hqInt.const_mul (3 * K)).add (hmulInt.const_mul 2)
  have hdom : ∀ᵐ x ∂μ, ‖rellichBulk j a b ψ f x‖ ≤
      3 * K * rellichEnergy a x + 2 * (|a j x| * |f x|) := by
    filter_upwards [hψbounds, hbbound] with x hψx hx
    rw [Real.norm_eq_abs]
    exact abs_rellichBulk_le j a b ψ f x hψx.1 hψx.2 hx
  have hdom' : ∀ᵐ x ∂μ, ‖rellichBulk j a b ψ f x‖ ≤
      ‖3 * K * rellichEnergy a x + 2 * (|a j x| * |f x|)‖ :=
    hdom.mono fun x hx ↦ hx.trans (le_abs_self _)
  refine ⟨hdomInt.mono hbulkMeas hdom', ?_⟩
  calc
    _ ≤ ∫ x, (3 * K * rellichEnergy a x + 2 * (|a j x| * |f x|)) ∂μ :=
      norm_integral_le_of_norm_le hdomInt hdom
    _ = 3 * K * (∫ x, rellichEnergy a x ∂μ) + 2 * (∫ x, |a j x| * |f x| ∂μ) := by
      rw [integral_add (hqInt.const_mul (3 * K)) (hmulInt.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      have hqWeighted := mul_le_mul_of_nonneg_left hqBudget (show 0 ≤ 3 * K by positivity)
      linarith

/-- Localization to a measurable region carrying the cutoff and its gradient. -/
theorem rellichBulk_integrable_and_abs_integral_le_on_active {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s)
    (j : ι) (a b : ι → X → ℝ) (ψ f : X → ℝ) {K W F : ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) (μ.restrict s))
    (hb : ∀ i, AEStronglyMeasurable (b i) (μ.restrict s))
    (hψ : AEStronglyMeasurable ψ (μ.restrict s))
    (hf : AEStronglyMeasurable f (μ.restrict s))
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hψbounds : ∀ᵐ x ∂μ.restrict s, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hbbound : ∀ᵐ x ∂μ.restrict s, Real.sqrt (rellichEnergy b x) ≤ K)
    (hvanish : ∀ᵐ x ∂μ, x ∉ s → (∀ i, b i x = 0) ∧ ψ x = 0)
    (hqInt : IntegrableOn (rellichEnergy a) s μ)
    (hfInt : IntegrableOn (fun x ↦ f x ^ 2) s μ)
    (hqBudget : (∫ x in s, rellichEnergy a x ∂μ) ≤ W)
    (hfBudget : (∫ x in s, f x ^ 2 ∂μ) ≤ F ^ 2) :
    Integrable (rellichBulk j a b ψ f) μ ∧
      |∫ x, rellichBulk j a b ψ f x ∂μ| ≤ 3 * K * W + 2 * Real.sqrt W * F := by
  have h := rellichBulk_integrable_and_abs_integral_le j a b ψ f ha hb hψ hf hK hF
    hψbounds hbbound hqInt hfInt hqBudget hfBudget
  have hbulkVanish : ∀ᵐ x ∂μ, x ∉ s → rellichBulk j a b ψ f x = 0 := by
    filter_upwards [hvanish] with x hx hxs
    obtain ⟨hbzero, hψzero⟩ := hx hxs
    simp [rellichBulk, hbzero, hψzero]
  have hIndicator : s.indicator (rellichBulk j a b ψ f) =ᵐ[μ] rellichBulk j a b ψ f := by
    filter_upwards [hbulkVanish] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem hxs, hx hxs]
  exact ⟨(IntegrableOn.integrable_indicator h.1 hs).congr hIndicator,
    (setIntegral_eq_integral_of_ae_compl_eq_zero hbulkVanish) ▸ h.2⟩

end ABG4.Rellich
