module

public import Harmonic.EuclideanWiener
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The Euclidean Wiener one-step generator

The law at time `h` is a translate of the standard Gaussian scaled by
`sqrt h`. The linear Taylor term has zero mean, and the quadratic term
integrates to the trace of the Hessian times `h / 2`. A third derivative
bound along each line segment gives a uniform remainder of order `h^(3/2)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Laplacian NNReal

public section

namespace Harmonic

noncomputable section

/-- The time-`h` distribution of Euclidean Wiener motion in terms of a fixed Gaussian. -/
theorem euclideanWiener_eval_eq_map_stdGaussian {n : ℕ} (x : Ambient n) (h : Time) :
    (euclideanWiener n x).map (fun p ↦ p h) =
      (stdGaussian (Ambient n)).map (fun z ↦ x + Real.sqrt (h : ℝ) • z) := by
  let e : Path ℝ → ℝ := fun p ↦ p h
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (h : ℝ) * t
  let E : ScalarPaths n → Fin n → ℝ := fun p i ↦ e (p i)
  let S : (Fin n → ℝ) → Fin n → ℝ := fun z i ↦ s (z i)
  let L : (Fin n → ℝ) → Ambient n := WithLp.toLp 2
  let T : Ambient n → Ambient n := fun z ↦ x + Real.sqrt (h : ℝ) • z
  let A : (Fin n → ℝ) → Ambient n := fun z ↦ x + L z
  have me : Measurable e := ContinuousMap.measurable_eval h
  have mE : Measurable E := .of_eval fun i ↦ me.comp (measurable_pi_apply i)
  have ms : Measurable s := by dsimp [s]; fun_prop
  have mS : Measurable S := .of_eval fun i ↦ ms.comp (measurable_pi_apply i)
  have mL : Measurable L := (PiLp.continuous_toLp 2 _).measurable
  have mA : Measurable A := measurable_const.add mL
  have mT : Measurable T := by dsimp [T]; fun_prop
  have hEval : wienerMeasure.map e = gaussianReal 0 h :=
    (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval h).map_eq
  have hScale : (gaussianReal 0 1).map s = gaussianReal 0 h := by
    dsimp only [s]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt h.coe_nonneg)
  have hE : (coordinateWiener n).map E = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 h) := by
    have (i : Fin n) : SigmaFinite (wienerMeasure.map e) := by rw [hEval]; infer_instance
    rw [coordinateWiener_eq_pi, Measure.pi_map_pi (fun _ ↦ me.aemeasurable)]
    simp only [hEval]
  have hS : (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map S =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 h) := by
    have (i : Fin n) : SigmaFinite ((gaussianReal 0 1).map s) := by rw [hScale]; infer_instance
    rw [Measure.pi_map_pi (fun _ ↦ ms.aemeasurable)]
    simp only [hScale]
  have hCompose : (fun p : Path (Ambient n) ↦ p h) ∘ assemblePaths x = A ∘ E := rfl
  have hScaledCompose : T ∘ L = A ∘ S := rfl
  rw [euclideanWiener_eq_map, Measure.map_map (ContinuousMap.measurable_eval h)
    (measurable_assemblePaths x), hCompose, ← Measure.map_map mA mE, hE,
    ← map_pi_eq_stdGaussian, Measure.map_map mT mL, hScaledCompose, ← Measure.map_map mA mS, hS]

private theorem stdGaussian_integral_coordinate_mul {n : ℕ} (i j : Fin n) :
    (∫ z : Ambient n, z.ofLp i * z.ofLp j ∂stdGaussian (Ambient n)) =
      if i = j then 1 else 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hCov := covarianceBilin_apply (μ := stdGaussian (Ambient n))
    IsGaussian.memLp_two_id (b i) (b j)
  rw [covarianceBilin_stdGaussian] at hCov
  simp only [id_eq, integral_id_stdGaussian] at hCov
  calc
    (∫ z : Ambient n, z.ofLp i * z.ofLp j ∂stdGaussian (Ambient n)) =
        innerSL ℝ (b i) (b j) := by
      simpa only [sub_zero, b, EuclideanSpace.basisFun_inner] using hCov.symm
    _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal i j

private theorem stdGaussian_integrable_coordinate_mul {n : ℕ} (i j : Fin n) :
    Integrable (fun z : Ambient n ↦ z.ofLp i * z.ofLp j) (stdGaussian (Ambient n)) := by
  have h₂ : MemLp (id : Ambient n → Ambient n) 2 (stdGaussian (Ambient n)) :=
    IsGaussian.memLp_two_id
  refine h₂.integrable_norm_pow' |>.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, pow_two]
  exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (norm_nonneg _) (norm_nonneg _)

private theorem stdGaussian_integral_quadratic {n : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ) :
    (∫ z : Ambient n, Q ![z, z] ∂stdGaussian (Ambient n)) =
      ∑ i : Fin n, Q ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ :=
    (continuousMultilinearCurryFin1 ℝ (Ambient n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      Q.curryLeft
  have hB (u v : Ambient n) : B u v = Q ![u, v] := by
    change continuousMultilinearCurryFin1 ℝ (Ambient n) ℝ (Q.curryLeft u) v = _
    rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    ext k
    fin_cases k <;> rfl
  have hSum (z : Ambient n) :
      Q ![z, z] = ∑ i : Fin n, ∑ j : Fin n, Q ![b j, b i] * (z.ofLp i * z.ofLp j) := by
    have hz : ∑ i : Fin n, z.ofLp i • b i = z := b.sum_repr z
    rw [← hB]
    conv_lhs => rw [← hz]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hB]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring
  simp_rw [hSum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, stdGaussian_integral_coordinate_mul, mul_ite, mul_one, mul_zero]
      simp
    · exact fun j _ ↦ (stdGaussian_integrable_coordinate_mul i j).const_mul _
  · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (stdGaussian_integrable_coordinate_mul i j).const_mul _

private theorem stdGaussian_integrable_quadratic {n : ℕ}
    (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ) :
    Integrable (fun z : Ambient n ↦ Q ![z, z]) (stdGaussian (Ambient n)) := by
  have h₂ : MemLp (id : Ambient n → Ambient n) 2 (stdGaussian (Ambient n)) :=
    IsGaussian.memLp_two_id
  have hNorm : Integrable (fun z : Ambient n ↦ ‖z‖ ^ (2 : ℕ)) (stdGaussian (Ambient n)) :=
    h₂.integrable_norm_pow'
  refine (hNorm.const_mul ‖Q‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  simpa [Fin.prod_univ_two, pow_two] using Q.le_opNorm ![z, z]

/-- A uniform cubic Taylor remainder gives a uniform one-step generator bound. -/
theorem gaussianGenerator_estimate {n : ℕ} {f : Ambient n → ℝ} (hf : Continuous f)
    {R C : ℝ} (hR : ∀ x, |f x| ≤ R) (hC : 0 ≤ C)
    (D₁ : Ambient n → Ambient n →L[ℝ] ℝ)
    (D₂ : Ambient n → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ)
    (hTaylor : ∀ x y, |f (x + y) - f x - D₁ x y - (1 / 2 : ℝ) * D₂ x ![y, y]| ≤
      C * ‖y‖ ^ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x (h : Time),
      |(∫ p, f (p h) ∂euclideanWiener n x) - f x -
        (h : ℝ) / 2 * ∑ i : Fin n, D₂ x
          ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]| ≤
          K * (Real.sqrt (h : ℝ)) ^ 3 := by
  let ν := stdGaussian (Ambient n)
  have h₃ : MemLp (id : Ambient n → Ambient n) 3 ν :=
    IsGaussian.memLp_id ν 3 (by norm_num)
  have hNorm : Integrable (fun z : Ambient n ↦ ‖z‖ ^ (3 : ℕ)) ν := h₃.integrable_norm_pow'
  refine ⟨C * (∫ z : Ambient n, ‖z‖ ^ (3 : ℕ) ∂ν), mul_nonneg hC
    (integral_nonneg fun _ ↦ by positivity), ?_⟩
  intro x h
  let s : ℝ := Real.sqrt (h : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = (h : ℝ) := Real.sq_sqrt h.coe_nonneg
  have hEval : (∫ p, f (p h) ∂euclideanWiener n x) = ∫ z, f (x + s • z) ∂ν := by
    rw [← integral_map (ContinuousMap.measurable_eval h).aemeasurable
      hf.aestronglyMeasurable, euclideanWiener_eval_eq_map_stdGaussian,
      integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hF : Integrable (fun z : Ambient n ↦ f (x + s • z)) ν :=
    (integrable_const R).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hR (x + s • z))
  have hL : Integrable (fun z : Ambient n ↦ D₁ x z) ν :=
    (D₁ x).integrable_comp IsGaussian.integrable_id
  have hLmean : (∫ z, D₁ x z ∂ν) = 0 := by
    simpa only [id_eq, integral_id_stdGaussian, map_zero, ν] using
      (D₁ x).integral_comp_comm (μ := ν) IsGaussian.integrable_id
  let rem : Ambient n → ℝ := fun z ↦
    f (x + s • z) - f x - s * D₁ x z - (h : ℝ) / 2 * D₂ x ![z, z]
  have hRem (z : Ambient n) : |rem z| ≤ (C * s ^ 3) * ‖z‖ ^ 3 := by
    have hScaledTaylor := hTaylor x (s • z)
    have hScaledQ : D₂ x ![s • z, s • z] = s ^ 2 * D₂ x ![z, z] := by
      have hVec : ![s • z, s • z] = fun i ↦ s • (![z, z] : Fin 2 → Ambient n) i := by
        ext i
        fin_cases i <;> rfl
      rw [hVec, (D₂ x).map_smul_univ]
      simp [pow_two]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow, ← mul_assoc,
      map_smul, smul_eq_mul, hScaledQ, hs₂] at hScaledTaylor
    convert hScaledTaylor using 3; ring
  have hRemIntegral : (∫ z, rem z ∂ν) =
      (∫ p, f (p h) ∂euclideanWiener n x) - f x -
        (h : ℝ) / 2 * ∑ i : Fin n, D₂ x
          ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] := by
    have hD : Integrable (fun z : Ambient n ↦ f (x + s • z) - f x) ν :=
      hF.sub (integrable_const (f x))
    have hDL : Integrable (fun z : Ambient n ↦ f (x + s • z) - f x - s * D₁ x z) ν :=
      hD.sub (hL.const_mul s)
    dsimp only [rem]
    rw [integral_sub hDL
        ((stdGaussian_integrable_quadratic (D₂ x)).const_mul ((h : ℝ) / 2)),
      integral_sub hD (hL.const_mul s),
      integral_sub hF (integrable_const (f x)), integral_const, probReal_univ, one_smul,
      integral_const_mul, hLmean, mul_zero, sub_zero, integral_const_mul]
    rw [show (∫ z, (D₂ x) ![z, z] ∂ν) = _ from stdGaussian_integral_quadratic (D₂ x), ← hEval]
  rw [← hRemIntegral, ← Real.norm_eq_abs]
  calc
    ‖∫ z, rem z ∂ν‖ ≤ ∫ z, (C * s ^ 3) * ‖z‖ ^ (3 : ℕ) ∂ν := by
      refine norm_integral_le_of_norm_le (hNorm.const_mul _) (Filter.Eventually.of_forall fun z ↦ ?_)
      simpa only [Real.norm_eq_abs] using hRem z
    _ = C * (∫ z : Ambient n, ‖z‖ ^ (3 : ℕ) ∂ν) * s ^ 3 := by
      rw [integral_const_mul]
      ring

private theorem iteratedDeriv_affine_line {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 3 f) {k : ℕ} (hk : k ≤ 3) (x y : Ambient n) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (x + s • y)) t =
      iteratedFDeriv ℝ k f (x + t • y) (fun _ ↦ y) := by
  let L : ℝ →L[ℝ] Ambient n := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hg : ContDiff ℝ 3 (fun z : Ambient n ↦ f (x + z)) := hf.comp (by fun_prop)
  change iteratedDeriv k ((fun z : Ambient n ↦ f (x + z)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg t (by exact_mod_cast hk),
    iteratedFDeriv_comp_add_left]
  simp [L]

private theorem uniform_quadraticTaylor {n : ℕ} {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f)
    {C : ℝ} (hC : 0 ≤ C) (h₃ : ∀ z, ‖iteratedFDeriv ℝ 3 f z‖ ≤ C) (x y : Ambient n) :
    |f (x + y) - f x - fderiv ℝ f x y - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![y, y]| ≤
      C * ‖y‖ ^ 3 := by
  let F : ℝ → ℝ := fun t ↦ f (x + t • y)
  let I := Icc (0 : ℝ) 1
  have hF : ContDiff ℝ 3 F := hf.comp (by fun_prop)
  have hDeriv (k : ℕ) (hk : k ≤ 3) {t : ℝ} (ht : t ∈ I) :
      iteratedDerivWithin k F I t = iteratedFDeriv ℝ k f (x + t • y) (fun _ ↦ y) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hF.of_le (by exact_mod_cast hk)).contDiffAt ht]
    exact iteratedDeriv_affine_line hf hk x y t
  have hEstimate : ∀ t ∈ I, ‖iteratedDerivWithin 3 F I t‖ ≤ C * ‖y‖ ^ 3 := by
    intro t ht
    rw [hDeriv 3 le_rfl ht]
    exact (by simpa using
      (iteratedFDeriv ℝ 3 f (x + t • y)).le_opNorm (fun _ ↦ y) :
      ‖iteratedFDeriv ℝ 3 f (x + t • y) (fun _ ↦ y)‖ ≤
        ‖iteratedFDeriv ℝ 3 f (x + t • y)‖ * ‖y‖ ^ 3).trans
        (mul_le_mul_of_nonneg_right (h₃ _) (by positivity))
  have hBound := taylor_mean_remainder_bound (f := F) (a := 0) (b := 1)
    (x := 1) (n := 2) hF.contDiffOn (by norm_num) hEstimate
  have h₀ : (0 : ℝ) ∈ I := by norm_num [I]
  have hVec : (fun _ : Fin 2 ↦ y) = ![y, y] := by
    ext i
    fin_cases i <;> rfl
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
    sub_zero, one_pow, mul_one, smul_eq_mul] at hBound
  change ‖F 1 - (F 0 + _ * iteratedDerivWithin 1 F I 0 +
    _ * iteratedDerivWithin 2 F I 0)‖ ≤ _ at hBound
  rw [hDeriv 1 (by decide) h₀, hDeriv 2 (by decide) h₀,
    iteratedFDeriv_one_apply, hVec] at hBound
  simp only [F, zero_smul, one_smul, add_zero, Real.norm_eq_abs] at hBound
  calc
    _ = |f (x + y) - (f x + fderiv ℝ f x y + (1 / 2 : ℝ) *
        iteratedFDeriv ℝ 2 f x ![y, y])| := by congr 1; ring
    _ ≤ C * ‖y‖ ^ 3 := by
      apply (by convert hBound using 1; norm_num : _ ≤ C * ‖y‖ ^ 3 / 2).trans
      linarith [mul_nonneg hC (show 0 ≤ ‖y‖ ^ (3 : ℕ) by positivity)]

/-- The one-step generator is half the Laplacian for bounded `C³` tests with bounded third
derivative, with an error bound uniform in the initial point. -/
theorem gaussianGenerator_estimate_contDiff {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 3 f) {R C : ℝ} (hR : ∀ x, |f x| ≤ R) (hC : 0 ≤ C)
    (h₃ : ∀ z, ‖iteratedFDeriv ℝ 3 f z‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x (h : Time),
      |(∫ p, f (p h) ∂euclideanWiener n x) - f x - (h : ℝ) * ((Δ f) x / 2)| ≤
        K * (Real.sqrt (h : ℝ)) ^ 3 := by
  obtain ⟨K, hK, hStep⟩ := gaussianGenerator_estimate hf.continuous hR hC
    (fderiv ℝ f) (iteratedFDeriv ℝ 2 f) (uniform_quadraticTaylor hf hC h₃)
  refine ⟨K, hK, fun x h ↦ ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  convert hStep x h using 3; ring

/-- The one-step generator estimate for compactly supported `C³` tests. -/
theorem gaussianGenerator_estimate_compactSupport {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x (h : Time),
      |(∫ p, f (p h) ∂euclideanWiener n x) - f x - (h : ℝ) * ((Δ f) x / 2)| ≤
        K * (Real.sqrt (h : ℝ)) ^ 3 := by
  obtain ⟨R, hR⟩ := hf.continuous.bounded_above_of_compact_support hcomp
  have h₃ : Continuous (iteratedFDeriv ℝ 3 f) := hf.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := h₃.bounded_above_of_compact_support (hcomp.iteratedFDeriv 3)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact gaussianGenerator_estimate_contDiff hf (by simpa only [Real.norm_eq_abs] using hR)
    hC₀ hC

/-- The Laplacian of a twice continuously differentiable Euclidean function is continuous. -/
theorem continuous_laplacian_of_contDiff {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply continuous_finsetSum
  intro i _
  have hCont : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ _).continuous.comp hCont

/-- The Laplacian preserves compact support. -/
theorem hasCompactSupport_laplacian {n : ℕ} {f : Ambient n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let tr : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Ambient n) ℝ → ℝ :=
    fun A ↦ ∑ i, A ![b i, b i]
  change HasCompactSupport (tr ∘ iteratedFDeriv ℝ 2 f)
  exact (hf.iteratedFDeriv 2).comp_left (by simp [tr])

end

end Harmonic
