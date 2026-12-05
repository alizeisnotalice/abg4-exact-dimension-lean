module

public import Harmonic.OutwardPotential
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Local energy of the outward potential

Interior integration by parts with the positive truncation of the actual potential.
The soft truncation is the primitive of a continuous nonnegative slope, so its
test function is continuously differentiable even at the truncation levels.
-/

@[expose] public noncomputable section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Gradient Laplacian Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_of_compact_support_on {K : Set E} {f : E → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hs : support f ⊆ K) :
    Integrable f volume :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrableOn_compact hK)

/-- The interior weak identity for a classical Laplace equation with a
continuously differentiable test compactly supported in the open domain. -/
theorem integral_inner_gradient_eq_neg_laplacian {D : Set E} (hD : IsOpen D)
    {u φ : E → ℝ} (hu : ContDiffOn ℝ 2 u D) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) :
    (∫ x, inner ℝ (∇ u x) (∇ φ x)) = -∫ x, (Δ u) x * φ x := by
  let b := stdOrthonormalBasis ℝ E
  let part (v : E → ℝ) (i : Fin (Module.finrank ℝ E)) (x : E) :=
    fderiv ℝ v x (b i)
  have hDu (i) : ContDiffOn ℝ 1 (part u i) D :=
    (hu.fderiv_of_isOpen hD (by norm_num)).clm_apply contDiffOn_const
  have hDφ (i) : Continuous (part φ i) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDDu (i) : ContinuousOn (part (part u i) i) D :=
    ((hDu i).continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_apply continuousOn_const
  have hInt₁ (i) : Integrable (fun x ↦ part u i x * part φ i x) volume := by
    refine integrable_of_compact_support_on hφc
      (((hDu i).continuousOn.mono hφD).mul (hDφ i).continuousOn) ?_
    intro x hx
    apply tsupport_fderiv_apply_subset ℝ (b i)
    apply subset_tsupport
    exact fun h => hx (by simp [part, h])
  have hInt₂ (i) : Integrable (fun x ↦ part (part u i) i x * φ x) volume :=
    integrable_of_compact_support_on hφc
      (((hDDu i).mono hφD).mul hφ.continuous.continuousOn)
      (fun x hx ↦ subset_tsupport φ (fun h ↦ hx (by simp [h])))
  have hInt₃ (i) : Integrable (fun x ↦ part u i x * φ x) volume :=
    integrable_of_compact_support_on hφc
      (((hDu i).continuousOn.mono hφD).mul hφ.continuous.continuousOn)
      (fun x hx ↦ subset_tsupport φ (fun h ↦ hx (by simp [h])))
  have hParts (i) : (∫ x, part u i x * part φ i x) = -∫ x, part (part u i) i x * φ x := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hInt₂ i) (hInt₁ i) (hInt₃ i)
      (fun x hx ↦ (hDu i).differentiableOn (by norm_num) x (hφD hx)
        |>.differentiableAt (hD.mem_nhds (hφD hx)))
      (fun x _ ↦ hφ.differentiable (by norm_num) x)
  have hGrad (x : E) : inner ℝ (∇ u x) (∇ φ x) = ∑ i, part u i x * part φ i x := by
    rw [← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (· * ·) (inner_gradient_left (f := u))
      ((real_inner_comm (∇ φ x) (b i)).trans (inner_gradient_left (f := φ)))
  have hLap (x : E) : (Δ u) x * φ x = ∑ i, part (part u i) i x * φ x := by
    by_cases hx : x ∈ D
    · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      have hd := ((hu.fderiv_of_isOpen hD (m := 1) (by norm_num)).differentiableOn
        (by norm_num) x hx).differentiableAt (hD.mem_nhds hx)
      simp [iteratedFDeriv_two_apply, part,
        fderiv_clm_apply hd (differentiableAt_const (b i))]
    · have h0 : φ x = 0 := notMem_support.mp (fun h ↦ hx (hφD (subset_tsupport φ h)))
      simp [h0]
  simp_rw [hGrad, hLap]
  rw [integral_finsetSum _ (fun i _ ↦ hInt₁ i), integral_finsetSum _ (fun i _ ↦ hInt₂ i)]
  simp_rw [hParts, Finset.sum_neg_distrib]

private def truncSlope (κ s : ℝ) : ℝ :=
  max 0 (min 1 ((s - κ) / κ))

private def softTrunc (κ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, truncSlope κ t

private theorem continuous_truncSlope (κ : ℝ) : Continuous (truncSlope κ) := by
  unfold truncSlope
  fun_prop

private theorem monotone_truncSlope {κ : ℝ} (hκ : 0 < κ) : Monotone (truncSlope κ) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_right h κ) hκ.le))

private theorem softTrunc_hasDerivAt (κ s : ℝ) :
    HasDerivAt (softTrunc κ) (truncSlope κ s) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_truncSlope κ).intervalIntegrable _ _)
    ((continuous_truncSlope κ).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuous_truncSlope κ).continuousAt

private theorem contDiff_softTrunc (κ : ℝ) : ContDiff ℝ 1 (softTrunc κ) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s ↦ (softTrunc_hasDerivAt κ s).differentiableAt,
    (continuous_truncSlope κ).congr (fun s ↦ (softTrunc_hasDerivAt κ s).deriv.symm)⟩

private theorem truncSlope_nonneg (κ s : ℝ) : 0 ≤ truncSlope κ s :=
  le_max_left _ _

private theorem truncSlope_le_one (κ s : ℝ) : truncSlope κ s ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem truncSlope_eq_zero {κ s : ℝ} (hκ : 0 < κ) (hs : s ≤ κ) :
    truncSlope κ s = 0 := by
  unfold truncSlope
  exact max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hκ.le))

private theorem softTrunc_nonneg_and_le {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) :
    0 ≤ softTrunc κ s ∧ softTrunc κ s ≤ s * truncSlope κ s := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hs (truncSlope_nonneg κ), ?_⟩
  calc
    _ ≤ ∫ t in (0 : ℝ)..s, truncSlope κ s :=
      intervalIntegral.integral_mono_on hs ((continuous_truncSlope κ).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (fun t ht ↦ monotone_truncSlope hκ ht.2)
    _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]

private theorem softTrunc_eq_zero {κ s : ℝ} (hκ : 0 < κ) (h₀ : 0 ≤ s) (hs : s ≤ κ) :
    softTrunc κ s = 0 := by
  obtain ⟨hn, hb⟩ := softTrunc_nonneg_and_le hκ h₀
  rw [truncSlope_eq_zero hκ hs, mul_zero] at hb
  exact le_antisymm hb hn

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_gradient {u : E → ℝ} {D : Set E} (hD : IsOpen D)
    (hu : ContDiffOn ℝ 1 u D) : ContinuousOn (∇ u) D := by
  exact (toDual ℝ E).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hD (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_zero_off_tsupport {u : E → ℝ} {x : E}
    (hx : x ∉ tsupport u) : ∇ u x = 0 := by
  have h : fderiv ℝ u x = 0 := notMem_support.mp (fun h ↦ hx (support_fderiv_subset ℝ h))
  simp [gradient, h]

/-- Caccioppoli testing by the squared cutoff times a soft positive truncation
of a nonnegative harmonic function extended by zero off its open domain. -/
private theorem truncated_caccioppoli {D : Set E} (hD : IsOpen D)
    {u η : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (hu₀ : ∀ x, 0 ≤ u x) (huD : ∀ x ∉ D, u x = 0)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    {κ : ℝ} (hκ : 0 < κ) :
    let A := fun x ↦ η x ^ 2 * truncSlope κ (u x) * ‖∇ u x‖ ^ 2
    Integrable A volume ∧
      (∫ x, A x) ≤ 4 * (∫ x, u x ^ 2 * ‖∇ η x‖ ^ 2) := by
  let A := fun x ↦ η x ^ 2 * truncSlope κ (u x) * ‖∇ u x‖ ^ 2
  let C := fun x ↦ 2 * η x * softTrunc κ (u x) * inner ℝ (∇ u x) (∇ η x)
  let B := fun x ↦ u x ^ 2 * ‖∇ η x‖ ^ 2
  let φ := fun x ↦ η x ^ 2 * softTrunc κ (u x)
  let K := tsupport η ∩ {x | κ ≤ u x}
  have hKclosed : IsClosed K :=
    (isClosed_tsupport _).inter (isClosed_le continuous_const huc)
  have hKc : IsCompact K := hηc.of_isClosed_subset hKclosed inter_subset_left
  have hKD : K ⊆ D := by
    intro x hx
    by_contra h
    have H : κ ≤ u x := hx.2
    rw [huD x h] at H
    exact hκ.not_ge H
  have hηZ {x : E} (hx : x ∉ tsupport η) : η x = 0 :=
    notMem_support.mp (fun h ↦ hx (subset_tsupport η h))
  have hφK : support φ ⊆ K := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hh
      exact hx (by simp [φ, hηZ hh])
    · by_contra hh
      exact hx (by simp [φ, softTrunc_eq_zero hκ (hu₀ x) (le_of_not_ge hh)])
  have hφs : tsupport φ ⊆ K := closure_minimal hφK hKclosed
  have hφc : HasCompactSupport φ := hKc.of_isClosed_subset (isClosed_tsupport _) hφs
  have hφD : tsupport φ ⊆ D := hφs.trans hKD
  have hφd : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ D
    · exact (hη.contDiffAt.pow 2).mul ((contDiff_softTrunc κ).contDiffAt.comp x
        ((hu x hx).1.of_le (by norm_num)))
    · have hz : φ =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        have hn := (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h ↦ hx (hφD h))
        filter_upwards [hn] with y hy
        exact notMem_support.mp (fun h ↦ hy (subset_tsupport φ h))
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hug : ContinuousOn (∇ u) K :=
    (continuousOn_gradient hD (hu.contDiffOn.of_le (by norm_num))).mono hKD
  have hηg : Continuous (∇ η) :=
    continuousOn_univ.mp (continuousOn_gradient isOpen_univ hη.contDiffOn)
  have hAin : Integrable A volume := by
    refine integrable_of_compact_support_on hKc
      ((hη.continuous.continuousOn.pow 2).mul
        (((continuous_truncSlope κ).comp huc).continuousOn) |>.mul (hug.norm.pow 2)) ?_
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hh
      exact hx (by simp [A, hηZ hh])
    · by_contra hh
      exact hx (by simp [A, truncSlope_eq_zero hκ (le_of_not_ge hh)])
  have hCin : Integrable C volume := by
    refine integrable_of_compact_support_on hKc
      (((continuousOn_const.mul hη.continuous.continuousOn).mul
        (((contDiff_softTrunc κ).continuous.comp huc).continuousOn)).mul
        (hug.inner hηg.continuousOn)) ?_
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hh
      exact hx (by simp [C, hηZ hh])
    · by_contra hh
      exact hx (by simp [C, softTrunc_eq_zero hκ (hu₀ x) (le_of_not_ge hh)])
  have hBin : Integrable B volume := by
    refine integrable_of_compact_support_on hηc
      ((huc.pow 2).mul (hηg.norm.pow 2)).continuousOn ?_
    exact fun x hx ↦ by
      by_contra hh
      exact hx (by simp [B, gradient_zero_off_tsupport hh])
  have hIdentity (x : E) : inner ℝ (∇ u x) (∇ φ x) = A x + C x := by
    by_cases hx : x ∈ D
    · have huf := ((hu x hx).1.differentiableAt (by norm_num)).hasFDerivAt
      have hηf := (hη.differentiable (by norm_num) x).hasFDerivAt
      have hp := (hηf.pow 2).mul ((softTrunc_hasDerivAt κ (u x)).comp_hasFDerivAt x huf)
      have hEval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (∇ u x)) hp.fderiv
      change fderiv ℝ φ x (∇ u x) = _ at hEval
      rw [real_inner_comm, inner_gradient_left, hEval]
      simp only [add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one,
        ← inner_gradient_left, real_inner_self_eq_norm_sq, Function.comp_apply]
      rw [real_inner_comm (∇ u x) (∇ η x)]
      change _ = A x + C x
      unfold A C
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    · have h0 := huD x hx
      simp [gradient_zero_off_tsupport (fun h ↦ hx (hφD h)), A, C, h0,
        truncSlope_eq_zero hκ hκ.le, softTrunc_eq_zero hκ le_rfl hκ.le]
  have hLapZero : ∀ x, (Δ u) x * φ x = 0 := by
    intro x
    by_cases hx : x ∈ D
    · have hu' : (Δ u) x = 0 := (hu x hx).2.eq_of_nhds
      rw [hu', zero_mul]
    · have h0 : φ x = 0 :=
        notMem_support.mp (fun h ↦ hx (hφD (subset_tsupport φ h)))
      rw [h0, mul_zero]
  have ht := integral_inner_gradient_eq_neg_laplacian hD hu.contDiffOn hφd hφc hφD
  simp_rw [hIdentity, hLapZero, integral_zero, neg_zero] at ht
  rw [integral_add hAin hCin] at ht
  have hAbsorb (x : E) : -C x ≤ A x / 2 + 2 * B x := by
    have hθ := softTrunc_nonneg_and_le hκ (hu₀ x)
    have hw := truncSlope_nonneg κ (u x)
    have hηx := hη₀ x
    have hθx := hθ.1
    have hprod := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (abs_real_inner_le_norm (∇ u x) (∇ η x)))
      (show 0 ≤ 2 * η x * softTrunc κ (u x) by positivity)
    have hθprod := mul_le_mul_of_nonneg_right hθ.2
      (show 0 ≤ 2 * η x * (‖∇ u x‖ * ‖∇ η x‖) by positivity)
    have hY : 2 * (η x * ‖∇ u x‖) * (u x * ‖∇ η x‖) ≤
        (η x * ‖∇ u x‖) ^ 2 / 2 + 2 * (u x * ‖∇ η x‖) ^ 2 := by
      nlinarith [sq_nonneg (η x * ‖∇ u x‖ - 2 * (u x * ‖∇ η x‖))]
    have hY' := mul_le_mul_of_nonneg_right hY hw
    have hW := mul_le_mul_of_nonneg_left (truncSlope_le_one κ (u x))
      (show 0 ≤ 2 * (u x * ‖∇ η x‖) ^ 2 by positivity)
    dsimp [A, B, C]
    linarith only [hprod, hθprod, hY', hW]
  have hInt := integral_mono hCin.neg ((hAin.div_const 2).add (hBin.const_mul 2)) hAbsorb
  change (∫ x, -C x) ≤ ∫ x, (A x / 2 + 2 * B x) at hInt
  rw [integral_neg, integral_add (hAin.div_const 2) (hBin.const_mul 2),
    integral_div, integral_const_mul] at hInt
  exact ⟨hAin, by linarith⟩

private theorem measurable_gradient (u : E → ℝ) : Measurable (∇ u) :=
  (toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ u)

private theorem truncSlope_inv_succ (n : ℕ) (s : ℝ) :
    truncSlope ((n + 1 : ℝ)⁻¹) s = max 0 (min 1 ((n + 1 : ℝ) * s - 1)) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  unfold truncSlope
  congr 2
  field_simp

/-- Boundary Caccioppoli estimate for the actual zero extension on the
physical side of the domain. The cutoff may meet the boundary. -/
theorem caccioppoli_up_to_boundary {D : Set E} (hD : IsOpen D)
    {u η : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x) :
    IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2) D ∧
      (∫ x in D, η x ^ 2 * ‖∇ u x‖ ^ 2) ≤ 4 * (∫ x, u x ^ 2 * ‖∇ η x‖ ^ 2) := by
  let κ (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  let A (n : ℕ) (x : E) := η x ^ 2 * truncSlope (κ n) (u x) * ‖∇ u x‖ ^ 2
  let F (x : E) := η x ^ 2 * ‖∇ u x‖ ^ 2
  let B := 4 * (∫ x, u x ^ 2 * ‖∇ η x‖ ^ 2)
  let μ : Measure E := volume.restrict D
  have hA (n) : Integrable (A n) volume ∧ (∫ x, A n x) ≤ B :=
    truncated_caccioppoli hD hu huc (fun x ↦ by
      by_cases hx : x ∈ D
      · exact (huPos x hx).le
      · rw [huD x hx]) huD hη hηc hη₀ (show 0 < κ n by unfold κ; positivity)
  have hAnn (n x) : 0 ≤ A n x := by
    have := truncSlope_nonneg (κ n) (u x)
    unfold A
    positivity
  have hFnn (x) : 0 ≤ F x := by unfold F; positivity
  have hFmeas : Measurable F := (hη.continuous.measurable.pow_const 2).mul
    ((measurable_gradient u).norm.pow_const 2)
  have hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ ENNReal.ofReal (A n x) := by
    apply (ae_restrict_mem hD.measurableSet).mono
    intro x hx n m hnm
    have hcast : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hn : truncSlope (κ n) (u x) ≤ truncSlope (κ m) (u x) := by
      simp only [κ, truncSlope_inv_succ]
      gcongr
      exact (huPos x hx).le
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (sq_nonneg _))
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ENNReal.ofReal (A n x)) atTop
      (𝓝 (ENNReal.ofReal (F x))) := by
    apply (ae_restrict_mem hD.measurableSet).mono
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / u x)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono ?_)
    intro m hm
    have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
    have hbig : 2 < (m + 1 : ℝ) * u x := by
      have hm'' : 2 / u x < (m + 1 : ℝ) := by linarith
      exact (div_lt_iff₀ (huPos x hx)).mp hm''
    have hs : truncSlope (κ m) (u x) = 1 := by
      change truncSlope ((m + 1 : ℝ)⁻¹) (u x) = 1
      rw [truncSlope_inv_succ, min_eq_left (by linarith), max_eq_right (by norm_num)]
    simp [A, F, hs]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hA n).1.restrict.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hmono ht
  have hBn : ∀ n, (∫⁻ x, ENNReal.ofReal (A n x) ∂μ) ≤ ENNReal.ofReal B := by
    intro n
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (A n x) ∂volume :=
        lintegral_mono' Measure.restrict_le_self (le_refl _)
      _ = ENNReal.ofReal (∫ x, A n x) :=
        (ofReal_integral_eq_lintegral_ofReal (hA n).1 (ae_of_all _ (hAnn n))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hA n).2
  have hBound : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B :=
    le_of_tendsto' hlim hBn
  have hInt : Integrable F μ :=
    (lintegral_ofReal_ne_top_iff_integrable hFmeas.aestronglyMeasurable
      (ae_of_all _ hFnn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hInt, ?_⟩
  change (∫ x, F x ∂μ) ≤ B
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hFnn)] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (by
    unfold B
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity))).mp hBound

/-- The positive post-site Brownian outward potential has finite cutoff
Dirichlet energy on the physical side, including up to its boundary. -/
theorem planarFluxPotential_caccioppoli_up_to_boundary {n : ℕ}
    {D : Set (Harmonic.Ambient (n + 1))} {H : ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : Harmonic.upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ Harmonic.planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Harmonic.Ambient (n + 1),
        dist z x ≤ s ∧ Metric.ball z (a * s) ⊆ Dᶜ)
    {η : Harmonic.Ambient (n + 1) → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x) :
    let u := Harmonic.planarFluxPotential D
    IntegrableOn (fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2) D ∧
      (∫ x in D, η x ^ 2 * ‖∇ u x‖ ^ 2) ≤ 4 * (∫ x, u x ^ 2 * ‖∇ η x‖ ^ 2) := by
  exact caccioppoli_up_to_boundary hD
    (Harmonic.harmonicOnNhd_planarFluxPotential hD hUpper hLower)
    (Harmonic.continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior)
    (fun _ hx ↦ Harmonic.planarFluxPotential_pos hD hConnected hUpper hLower hx)
    (fun _ hx ↦ Harmonic.planarFluxPotential_eq_zero_of_notMem hD hx) hη hηc hη₀

/-- Distributional first derivative of a classical (C^1) function against
each direction and each test compactly supported in the open domain. -/
theorem integral_directional_test_eq_neg_gradient {D : Set E} (hD : IsOpen D)
    {u φ : E → ℝ} (hu : ContDiffOn ℝ 1 u D) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) (e : E) :
    (∫ x in D, u x * fderiv ℝ φ x e) = -∫ x in D, inner ℝ (∇ u x) e * φ x := by
  simp only [inner_gradient_left]
  have hsφ {x : E} (hx : x ∉ tsupport φ) : φ x = 0 :=
    notMem_support.mp (fun h ↦ hx (subset_tsupport φ h))
  have hsφ' {x : E} (hx : x ∉ tsupport φ) : fderiv ℝ φ x e = 0 :=
    notMem_support.mp (fun h ↦ hx (tsupport_fderiv_apply_subset ℝ e (subset_tsupport _ h)))
  have hDu : ContinuousOn (fun x ↦ fderiv ℝ u x e) D :=
    (hu.continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_apply continuousOn_const
  have hDφ : Continuous (fun x ↦ fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hI₁ : Integrable (fun x ↦ fderiv ℝ u x e * φ x) volume :=
    integrable_of_compact_support_on hφc
      ((hDu.mono hφD).mul hφ.continuous.continuousOn) (fun x hx ↦ by
        by_contra hh
        exact hx (by simp [hsφ hh]))
  have hI₂ : Integrable (fun x ↦ u x * fderiv ℝ φ x e) volume :=
    integrable_of_compact_support_on hφc
      ((hu.continuousOn.mono hφD).mul hDφ.continuousOn) (fun x hx ↦ by
        by_contra hh
        exact hx (by simp [hsφ' hh]))
  have hI₃ : Integrable (fun x ↦ u x * φ x) volume :=
    integrable_of_compact_support_on hφc
      ((hu.continuousOn.mono hφD).mul hφ.continuous.continuousOn) (fun x hx ↦ by
        by_contra hh
        exact hx (by simp [hsφ hh]))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [hsφ' (fun h ↦ hx (hφD h)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [hsφ (fun h ↦ hx (hφD h)), mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI₁ hI₂ hI₃
    (fun x hx ↦ (hu.differentiableOn (by norm_num) x (hφD hx)).differentiableAt
      (hD.mem_nhds (hφD hx))) (fun x _ ↦ hφ.differentiable (by norm_num) x)

/-- (H^1) membership on each physical ball cap, stated as the two (L^2)
memberships and the defining distributional gradient identity. The ball may
cross the boundary of the connected outward domain. -/
theorem planarFluxPotential_h1_on_ball_cap {n : ℕ}
    {D : Set (Harmonic.Ambient (n + 1))} {H : ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : Harmonic.upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ Harmonic.planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Harmonic.Ambient (n + 1),
        dist z x ≤ s ∧ Metric.ball z (a * s) ⊆ Dᶜ)
    (c : Harmonic.Ambient (n + 1)) {r : ℝ} (hr : 0 < r) :
    let C := D ∩ Metric.ball c r
    let u := Harmonic.planarFluxPotential D
    MemLp u 2 (volume.restrict C) ∧ MemLp (∇ u) 2 (volume.restrict C) ∧
      ∀ (φ : Harmonic.Ambient (n + 1) → ℝ) (e : Harmonic.Ambient (n + 1)),
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ C →
        (∫ x in C, u x * fderiv ℝ φ x e) = -∫ x in C, inner ℝ (∇ u x) e * φ x := by
  let C := D ∩ Metric.ball c r
  let u := Harmonic.planarFluxPotential D
  let η : ContDiffBump c := ⟨r, r + 1, hr, by linarith⟩
  have hC : IsOpen C := hD.inter Metric.isOpen_ball
  have hu := Harmonic.continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior
  have hg := (planarFluxPotential_caccioppoli_up_to_boundary hD hConnected hUpper hLower
    hExterior η.contDiff η.hasCompactSupport η.nonneg').1
  have hCη : EqOn (fun x ↦ (η x) ^ 2 * ‖∇ u x‖ ^ 2) (fun x ↦ ‖∇ u x‖ ^ 2) C := by
    intro x hx
    change (η x) ^ 2 * ‖∇ u x‖ ^ 2 = ‖∇ u x‖ ^ 2
    rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2), one_pow, one_mul]
  refine ⟨(memLp_two_iff_integrable_sq_norm hu.measurable.aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq_norm (measurable_gradient u).aestronglyMeasurable).mpr ?_, ?_⟩
  · have hi : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (Metric.closedBall c r) volume :=
      (hu.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c r)
    exact hi.mono_set (fun _ hx ↦ Metric.ball_subset_closedBall hx.2)
  · exact (integrableOn_congr_fun hCη hC.measurableSet).mp (hg.mono_set inter_subset_left)
  · intro φ e hφ hφc hφC
    have h := Harmonic.harmonicOnNhd_planarFluxPotential hD hUpper hLower
    exact integral_directional_test_eq_neg_gradient hC
      ((h.mono inter_subset_left).contDiffOn.of_le (by norm_num)) hφ hφc hφC e

private theorem truncSlope_eq_one {κ s : ℝ} (hκ : 0 < κ) (hs : 2 * κ ≤ s) :
    truncSlope κ s = 1 := by
  have h : 1 ≤ (s - κ) / κ := (le_div_iff₀ hκ).mpr (by linarith)
  rw [truncSlope, min_eq_left h, max_eq_right zero_le_one]

private theorem softTrunc_error {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) :
    s - 2 * κ ≤ softTrunc κ s ∧ softTrunc κ s ≤ s := by
  obtain ⟨hn, hb⟩ := softTrunc_nonneg_and_le hκ hs
  refine ⟨?_, hb.trans (mul_le_of_le_one_right hs (truncSlope_le_one κ s))⟩
  by_cases h : s ≤ 2 * κ
  · exact (sub_nonpos.mpr h).trans hn
  · have heq : (∫ t in (2 * κ)..s, truncSlope κ t) = s - 2 * κ := by
      rw [show (∫ t in (2 * κ)..s, truncSlope κ t) = ∫ _t in (2 * κ)..s, (1 : ℝ) from
        intervalIntegral.integral_congr fun t ht ↦ truncSlope_eq_one hκ
          ((uIcc_of_le (le_of_not_ge h) ▸ ht : t ∈ Icc (2 * κ) s).1)]
      simp [smul_eq_mul]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_truncSlope κ).intervalIntegrable (μ := volume) 0 (2 * κ))
      ((continuous_truncSlope κ).intervalIntegrable (2 * κ) s)
    rw [heq] at hsplit
    have hp := (softTrunc_nonneg_and_le hκ (show 0 ≤ 2 * κ by positivity)).1
    change 0 ≤ ∫ t in (0 : ℝ)..(2 * κ), truncSlope κ t at hp
    change s - 2 * κ ≤ ∫ t in (0 : ℝ)..s, truncSlope κ t
    linarith

private theorem softTrunc_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ ↦ softTrunc ((n + 1 : ℝ)⁻¹) s) atTop (𝓝 s) := by
  have hk : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl : Tendsto (fun n : ℕ ↦ s - 2 * (n + 1 : ℝ)⁻¹) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub (hk.const_mul (2 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n ↦ (softTrunc_error (by positivity : 0 < (n + 1 : ℝ)⁻¹) hs).1)
    (fun n ↦ (softTrunc_error (by positivity : 0 < (n + 1 : ℝ)⁻¹) hs).2)

private theorem truncSlope_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ truncSlope ((n + 1 : ℝ)⁻¹) s) atTop (𝓝 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / s)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono ?_)
  intro m hm
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hbig : 2 < (m + 1 : ℝ) * s := (div_lt_iff₀ hs).mp (by linarith)
  change 1 = truncSlope ((m + 1 : ℝ)⁻¹) s
  rw [truncSlope_inv_succ, min_eq_left (by linarith), max_eq_right zero_le_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem tendsto_eLpNorm_two_of_domination
    {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {F : ℕ → E → G} {f : E → G} {b : E → ℝ} {μ : Measure E}
    (hFm : ∀ n, Measurable (F n)) (hfm : Measurable f) (hB : MemLp b 2 μ)
    (hBound : ∀ n, ∀ᵐ x ∂μ, ‖F n x - f x‖ ≤ ‖b x‖)
    (hT : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ eLpNorm (F n - f) 2 μ) atTop (𝓝 0) := by
  have hL := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖F n x - f x‖ₑ ^ (2 : ℝ)) (f := fun _ ↦ 0)
    (fun x ↦ ‖b x‖ₑ ^ (2 : ℝ))
    (fun n ↦ ((hFm n).sub hfm).eNorm.pow_const _)
    (fun n ↦ (hBound n).mono fun x hx ↦ ENNReal.rpow_le_rpow
      (by simpa only [eNorm_le_iff_norm_le] using hx) (by norm_num))
    (by simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hB.eLpNorm_lt_top).ne)
    (hT.mono fun x hx ↦ by
      have hdiff : Tendsto (fun n ↦ F n x - f x) atTop (𝓝 (0 : G)) := by
        simpa using hx.sub (tendsto_const_nhds (x := f x))
      have hcont : Continuous (fun z : G ↦ ‖z‖ₑ ^ (2 : ℝ)) :=
        ENNReal.continuous_rpow_const.comp continuous_eNorm
      simpa [Function.comp_def] using (hcont.tendsto (0 : G)).comp hdiff)
  have hL' := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp hL
  simpa only [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num) (((hFm _).sub hfm).aestronglyMeasurable), ENNReal.toReal_ofNat, Pi.sub_apply,
    Function.comp_def]
    using hL'

/-- The localized pair belongs to the closure of classical compactly supported
gradient pairs. The test supports lie inside the physical window (Dcap W). -/
theorem cutoff_interior_gradient_pair_closure {D W : Set E} (hD : IsOpen D)
    {u η : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hηW : tsupport η ⊆ W) :
    let μ : Measure E := volume.restrict (D ∩ W)
    let U : E → ℝ := fun x ↦ η x * u x
    let G : E → E := fun x ↦ η x • ∇ u x + u x • ∇ η x
    ∃ (hU : MemLp U 2 μ) (hG : MemLp G 2 μ),
      (hU.toLp U, hG.toLp G) ∈ closure
        {q : Lp ℝ 2 μ × Lp E 2 μ | ∃ φ : E → ℝ,
          ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∩ W ∧
          q.1 =ᵐ[μ] φ ∧ q.2 =ᵐ[μ] ∇ φ} := by
  let μ : Measure E := volume.restrict (D ∩ W)
  let U := fun x ↦ η x * u x
  let A := fun x ↦ η x • ∇ u x
  let B := fun x ↦ u x • ∇ η x
  let G := fun x ↦ A x + B x
  let κ (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  let φ (n : ℕ) := fun x ↦ η x * softTrunc (κ n) (u x)
  have hκ (n : ℕ) : 0 < κ n := by unfold κ; positivity
  have hu₀ (x : E) : 0 ≤ u x := by
    by_cases hx : x ∈ D
    · exact (huPos x hx).le
    · rw [huD x hx]
  have hK (n : ℕ) : tsupport (φ n) ⊆ tsupport η ∩ {x | κ n ≤ u x} := by
    refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩)
      ((isClosed_tsupport η).inter (isClosed_le continuous_const huc))
    · by_contra hh
      have h0 : η x = 0 :=
        notMem_support.mp (fun h ↦ hh (subset_tsupport η h))
      exact hx (by simp [φ, h0])
    · by_contra hh
      exact hx (by simp [φ, softTrunc_eq_zero (hκ n) (hu₀ x) (le_of_not_ge hh)])
  have hφc (n : ℕ) : HasCompactSupport (φ n) :=
    hηc.of_isClosed_subset (isClosed_tsupport _) ((hK n).trans inter_subset_left)
  have hφs (n : ℕ) : tsupport (φ n) ⊆ D ∩ W := by
    intro x hx
    obtain ⟨hηx, hux⟩ := hK n hx
    refine ⟨?_, hηW hηx⟩
    by_contra h
    change κ n ≤ u x at hux
    rw [huD x h] at hux
    exact (hκ n).not_ge hux
  have hφ (n : ℕ) : ContDiff ℝ 1 (φ n) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ D
    · exact hη.contDiffAt.mul ((contDiff_softTrunc (κ n)).contDiffAt.comp x
        ((hu x hx).1.of_le (by norm_num)))
    · have hz : φ n =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        have hn := (isClosed_tsupport (φ n)).isOpen_compl.mem_nhds
          (fun h ↦ hx (hφs n h).1)
        filter_upwards [hn] with y hy
        exact notMem_support.mp (fun h ↦ hy (subset_tsupport (φ n) h))
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hφg (n : ℕ) {x : E} (hx : x ∈ D) :
      ∇ (φ n) x = truncSlope (κ n) (u x) • A x + softTrunc (κ n) (u x) • ∇ η x := by
    have huf := ((hu x hx).1.differentiableAt (by norm_num)).hasFDerivAt
    have hηf := (hη.differentiable (by norm_num) x).hasFDerivAt
    have h := (hηf.mul ((softTrunc_hasDerivAt (κ n) (u x)).comp_hasFDerivAt x huf)).fderiv
    change fderiv ℝ (φ n) x = _ at h
    apply (toDual ℝ E).injective
    rw [toDual_gradient, h]
    simp only [map_add, map_smul, toDual_gradient, Function.comp_apply, A, smul_smul]
    rw [mul_comm (η x)]
  have hηg : Continuous (∇ η) :=
    continuousOn_univ.mp (continuousOn_gradient isOpen_univ hη.contDiffOn)
  have hAmeas : Measurable A := hη.continuous.measurable.smul (measurable_gradient u)
  have hBcont : Continuous B := huc.smul hηg
  have hUc : Continuous U := hη.continuous.mul huc
  have hU : MemLp U 2 μ :=
    MemLp.mono_measure Measure.restrict_le_self
      (hUc.memLp_of_hasCompactSupport (hηc.mul_right (f' := u)) (p := 2) (μ := volume))
  have hA : MemLp A 2 μ := by
    have hi := (caccioppoli_up_to_boundary hD hu huc huPos huD hη hηc hη₀).1
    refine (memLp_two_iff_integrable_sq_norm hAmeas.aestronglyMeasurable).mpr ?_
    have hi' : Integrable (fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2) μ :=
      hi.mono_set (show D ∩ W ⊆ D from inter_subset_left)
    simpa [A, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using hi'
  have hBc : HasCompactSupport B := by
    refine hηc.mono' (fun x hx ↦ ?_)
    by_contra hh
    exact hx (by simp [B, gradient_zero_off_tsupport hh])
  have hB : MemLp B 2 μ :=
    MemLp.mono_measure Measure.restrict_le_self
      (hBcont.memLp_of_hasCompactSupport hBc (p := 2) (μ := volume))
  have hG : MemLp G 2 μ := hA.add hB
  have hφLp (n : ℕ) : MemLp (φ n) 2 μ :=
    MemLp.mono_measure Measure.restrict_le_self
      ((hφ n).continuous.memLp_of_hasCompactSupport (hφc n) (p := 2) (μ := volume))
  have hφgLp (n : ℕ) : MemLp (∇ (φ n)) 2 μ := by
    have hgc : Continuous (∇ (φ n)) :=
      continuousOn_univ.mp (continuousOn_gradient isOpen_univ (hφ n).contDiffOn)
    have hcs : HasCompactSupport (∇ (φ n)) := by
      refine (hφc n).mono' (fun x hx ↦ ?_)
      by_contra hh
      exact hx (gradient_zero_off_tsupport hh)
    exact MemLp.mono_measure Measure.restrict_le_self
      (hgc.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume))
  have hφT : Tendsto (fun n ↦ (hφLp n).toLp (φ n)) atTop (𝓝 (hU.toLp U)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' φ hφLp U hU]
    refine tendsto_eLpNorm_two_of_domination (fun n ↦ (hφ n).continuous.measurable)
      hUc.measurable hU (fun n ↦ ae_of_all μ (fun x ↦ ?_)) (ae_of_all μ (fun x ↦ ?_))
    · have hθ := (softTrunc_nonneg_and_le (hκ n) (hu₀ x)).1
      have hb := (softTrunc_error (hκ n) (hu₀ x)).2
      change ‖η x * softTrunc (κ n) (u x) - η x * u x‖ ≤ ‖η x * u x‖
      simp only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hu₀ x)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
    · exact (softTrunc_tendsto (hu₀ x)).const_mul (η x)
  have hμD : ∀ᵐ x ∂μ, x ∈ D :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (ae_restrict_mem hD.measurableSet)
  have hφgT : Tendsto (fun n ↦ (hφgLp n).toLp (∇ (φ n))) atTop (𝓝 (hG.toLp G)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ ∇ (φ n)) hφgLp G hG]
    refine tendsto_eLpNorm_two_of_domination (fun n ↦ measurable_gradient (φ n))
      (hAmeas.add hBcont.measurable) (hA.norm.add hB.norm) (fun n ↦ ?_) ?_
    · refine hμD.mono (fun x hx ↦ ?_)
      have hw₀ := truncSlope_nonneg (κ n) (u x)
      have hw₁ := truncSlope_le_one (κ n) (u x)
      have hθ₀ := (softTrunc_nonneg_and_le (hκ n) (hu₀ x)).1
      have hθ₁ := (softTrunc_error (hκ n) (hu₀ x)).2
      rw [hφg n hx]
      change ‖_ - (A x + u x • ∇ η x)‖ ≤ ‖‖A x‖ + ‖B x‖‖
      rw [show truncSlope (κ n) (u x) • A x + softTrunc (κ n) (u x) • ∇ η x -
          (A x + u x • ∇ η x) =
        (truncSlope (κ n) (u x) - 1) • A x + (softTrunc (κ n) (u x) - u x) • ∇ η x by
        simp only [sub_smul, one_smul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs]
        have hb : |truncSlope (κ n) (u x) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (A x))
      · change ‖(softTrunc (κ n) (u x) - u x) • ∇ η x‖ ≤ ‖u x • ∇ η x‖
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hu₀ x), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          (norm_nonneg _)
    · refine hμD.mono (fun x hx ↦ ?_)
      simp_rw [hφg _ hx]
      have h₁ := (truncSlope_tendsto (huPos x hx)).smul
        (tendsto_const_nhds (x := A x))
      have h₂ := (softTrunc_tendsto (hu₀ x)).smul
        (tendsto_const_nhds (x := ∇ η x))
      simpa only [one_smul] using h₁.add h₂
  refine ⟨hU, hG, mem_closure_of_tendsto (hφT.prodMk_nhds hφgT) ?_⟩
  exact Eventually.of_forall fun n ↦
    ⟨φ n, hφ n, hφc n, hφs n, (hφLp n).coeFn_toLp, (hφgLp n).coeFn_toLp⟩

/-- The actual Brownian outward potential, localized by a compact cutoff,
belongs to the zero-boundary closure in the physical window. -/
theorem planarFluxPotential_cutoff_gradient_pair_closure {n : ℕ}
    {D W : Set (Harmonic.Ambient (n + 1))} {H : ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : Harmonic.upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ Harmonic.planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Harmonic.Ambient (n + 1),
        dist z x ≤ s ∧ Metric.ball z (a * s) ⊆ Dᶜ)
    {η : Harmonic.Ambient (n + 1) → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hηW : tsupport η ⊆ W) :
    let μ : Measure (Harmonic.Ambient (n + 1)) := volume.restrict (D ∩ W)
    let u := Harmonic.planarFluxPotential D
    let U := fun x ↦ η x * u x
    let G := fun x ↦ η x • ∇ u x + u x • ∇ η x
    ∃ (hU : MemLp U 2 μ) (hG : MemLp G 2 μ),
      (hU.toLp U, hG.toLp G) ∈ closure
        {q : Lp ℝ 2 μ × Lp (Harmonic.Ambient (n + 1)) 2 μ |
          ∃ φ : Harmonic.Ambient (n + 1) → ℝ,
            ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∩ W ∧
            q.1 =ᵐ[μ] φ ∧ q.2 =ᵐ[μ] ∇ φ} :=
  cutoff_interior_gradient_pair_closure hD
    (Harmonic.harmonicOnNhd_planarFluxPotential hD hUpper hLower)
    (Harmonic.continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior)
    (fun _ hx ↦ Harmonic.planarFluxPotential_pos hD hConnected hUpper hLower hx)
    (fun _ hx ↦ Harmonic.planarFluxPotential_eq_zero_of_notMem hD hx)
    hη hηc hη₀ hηW

end ABG4.Rellich
