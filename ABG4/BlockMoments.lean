module

public import ABG4.Innovations
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace ABG4
open Set Filter MeasureTheory Finset
open scoped ENNReal

/-- The exponential tail of an actual nonnegative log-width increment
implies the explicit second moment required by the block strong law. -/
theorem second_moment_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {J : Ω → ℝ} (hm : AEMeasurable J μ) (hj : 0 ≤ᵐ[μ] J)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (tail : ∀ t > 0, μ {ω | t < J ω} ≤ ENNReal.ofReal (C * Real.exp (-b*t))) :
    MemLp J 2 μ ∧ (∫ ω, (J ω)^2 ∂μ) ≤ 2*C/b^2 := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let g (t : ℝ) := C*(t*Real.exp (-b*t))
  have hInt : Integrable g ν := by
    apply Integrable.const_mul
    change IntegrableOn (fun t : ℝ => t*Real.exp (-b*t)) (Ioi 0)
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) (by norm_num) hb)
  have hg : 0 ≤ᵐ[ν] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg hC (mul_nonneg (mem_Ioi.mp ht).le (Real.exp_nonneg _))
  have integral_g : (∫ t, g t ∂ν) = C/b^2 := by
    rw [show g = fun t => C*(t*Real.exp (-b*t)) by rfl, integral_const_mul]
    have eq := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (by norm_num) (by norm_num) hb
    norm_num only [Real.rpow_one, one_add_one_eq_two, div_one, mul_one] at eq
    have gamma : Real.Gamma 2 = 1 := by simp
    rw [gamma, mul_one, Real.rpow_neg hb.le, Real.rpow_two] at eq
    change C * (∫ (t : ℝ) in Ioi 0, t * Real.exp (-b*t)) = C / b^2
    rw [eq, div_eq_mul_inv]
  have hlayer : (∫⁻ ω, ENNReal.ofReal ((J ω)^2) ∂μ) =
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ {ω | t < J ω} * ENNReal.ofReal t := by
    simpa only [Real.rpow_two, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] using
      lintegral_rpow_eq_lintegral_meas_lt_mul μ hj hm (p := 2) (by norm_num)
  have hbound : (∫⁻ ω, ENNReal.ofReal ((J ω)^2) ∂μ) ≤ ENNReal.ofReal (2*C/b^2) := by
    rw [hlayer]
    have est : (∫⁻ t, μ {ω | t < J ω} * ENNReal.ofReal t ∂ν) ≤
        ∫⁻ t, ENNReal.ofReal (g t) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      calc
        _ ≤ ENNReal.ofReal (C*Real.exp (-b*t))*ENNReal.ofReal t := by gcongr; exact tail t ht'
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [g]; ring
    calc
      _ ≤ ENNReal.ofReal 2 * ∫⁻ t, ENNReal.ofReal (g t) ∂ν := by gcongr
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hInt hg, integral_g, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hsq : Integrable (fun ω => (J ω)^2) μ := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound

/-- The constant in the physical R36/R42 log-width tail gives the stated
uniform second moment, with no floating-point or native evaluation. -/
theorem marked_log_width_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {J : Ω → ℝ} (hm : AEMeasurable J μ) (hj : 0 ≤ᵐ[μ] J)
    (tail : ∀ t > 0,
      μ {ω | t < J ω} ≤ ENNReal.ofReal ((2:ℝ)^100400 * Real.exp (-((2:ℝ)^60004)⁻¹*t))) :
    MemLp J 2 μ ∧ (∫ ω, (J ω)^2 ∂μ) ≤ (2:ℝ)^220409 := by
  have h := second_moment_of_exponential_tail μ hm hj (by positivity) (by positivity) tail
  have arith : 2*(2:ℝ)^100400 / (((2:ℝ)^60004)⁻¹)^2 = (2:ℝ)^220409 := by
    rw [inv_pow, div_inv_eq_mul, show (2:ℝ)*2^100400 = 2^100401 from (pow_succ' (2:ℝ) 100400).symm,
      ← pow_mul, ← pow_add]
  simpa only [arith] using h

/-- A pointwise information bound by an affine function of the log-width
increment supplies the corresponding marginal second moment. -/
theorem information_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J Y : Ω → ℝ}
    (hJ : MemLp J 2 μ) (hm : AEMeasurable Y μ)
    {a L V : ℝ} (hV : (∫ ω, (J ω)^2 ∂μ) ≤ V)
    (bound : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ L*(a+J ω)) :
    MemLp Y 2 μ ∧ (∫ ω, (Y ω)^2 ∂μ) ≤ 2*L^2*(a^2+V) := by
  have he : ∀ᵐ ω ∂μ, (Y ω)^2 ≤ (2*L^2)*(a^2+(J ω)^2) := by
    filter_upwards [bound] with ω h
    calc
      _ ≤ (L*(a+J ω))^2 := pow_le_pow_left₀ h.1 h.2 2
      _ = L^2 * (a+J ω)^2 := mul_pow _ _ _
      _ ≤ L^2 * (2*(a^2+(J ω)^2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-J ω)])
        (sq_nonneg L)
      _ = _ := by ring
  have hInt : Integrable (fun ω => (2*L^2)*(a^2+(J ω)^2)) μ :=
    ((integrable_const _).add hJ.integrable_sq).const_mul _
  have hY : Integrable (fun ω => (Y ω)^2) μ := by
    apply hInt.mono' ((hm.pow_const 2).aestronglyMeasurable)
    filter_upwards [he] with ω h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y ω))] using h
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hY, ?_⟩
  calc
    _ ≤ ∫ ω, (2*L^2)*(a^2+(J ω)^2) ∂μ := integral_mono_ae hY hInt he
    _ = 2*L^2*(a^2+∫ ω, (J ω)^2 ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hJ.integrable_sq, integral_const]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hV _) (by positivity)

/-- A uniform conditional tail on countably many prefix cylinders transfers
to the actual marginal law. The weighted inequality includes zero-mass
cylinders without requiring their conditional laws to be defined. -/
theorem measure_le_of_prefix_tail {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (cells : ι → Set Ω)
    (hm : ∀ v, MeasurableSet (cells v)) (hd : Pairwise fun v w => Disjoint (cells v) (cells w))
    (full : ∀ᵐ ω ∂μ, ω ∈ ⋃ v, cells v) {A : Set Ω} (hA : MeasurableSet A) {q : ℝ≥0∞}
    (h : ∀ v, (μ.restrict (cells v)) A ≤ μ (cells v) * q) : μ A ≤ q := by
  have hsplit : A =ᵐ[μ] ⋃ v, A ∩ cells v := by
    filter_upwards [full] with ω hω
    constructor
    · intro ha
      obtain ⟨v, hv⟩ := mem_iUnion.mp hω
      exact mem_iUnion.mpr ⟨v, ha, hv⟩
    · intro ha
      obtain ⟨_, hv⟩ := mem_iUnion.mp ha
      exact hv.1
  have hsub : Pairwise fun v w => Disjoint (A ∩ cells v) (A ∩ cells w) :=
    fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
  have hone : μ (⋃ v, cells v) = 1 := by
    have hu : (⋃ v, cells v) =ᵐ[μ] univ := by
      filter_upwards [full] with ω hw
      exact ⟨fun _ => mem_univ ω, fun _ => hw⟩
    rw [measure_congr hu, measure_univ]
  rw [measure_congr hsplit, measure_iUnion hsub (fun v => hA.inter (hm v))]
  calc
    _ ≤ ∑' v, μ (cells v) * q := tsum_le_tsum fun v => by
      rw [← Measure.restrict_apply hA]
      exact h v
    _ = q := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hd hm, hone, one_mul]

/-- Cauchy–Schwarz bounds the normalized second moment of a block by the
largest one-generation bound. Independence is unnecessary. -/
theorem block_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) {V : ℝ}
    (hm : ∀ i ∈ s, MemLp (X i) 2 μ) (hV : ∀ i ∈ s, (∫ ω, (X i ω)^2 ∂μ) ≤ V) :
    MemLp (fun ω => ∑ i ∈ s, X i ω) 2 μ ∧
      (∫ ω, (∑ i ∈ s, X i ω)^2 ∂μ) ≤ (s.card:ℝ)^2 * V := by
  have hsum : MemLp (fun ω => ∑ i ∈ s, X i ω) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum _ hm
  have hsq (i : ι) (hi : i ∈ s) : Integrable (fun ω => (X i ω)^2) μ := (hm i hi).integrable_sq
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∫ ω, (s.card:ℝ) * ∑ i ∈ s, (X i ω)^2 ∂μ := by
      apply integral_mono hsum.integrable_sq ((integrable_finsetSum s hsq).const_mul _)
      intro ω
      have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (f := fun _ => (1:ℝ)) (g := fun i => (X i ω)^2) (r := fun i => X i ω)
        (fun _ _ => by norm_num) (fun _ _ => sq_nonneg _) (fun _ _ => by ring_nf; rfl)
      simpa using H
    _ = (s.card:ℝ) * ∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum s hsq]
    _ ≤ (s.card:ℝ) * ∑ _i ∈ s, V := mul_le_mul_of_nonneg_left
      (sum_le_sum hV) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

end ABG4
