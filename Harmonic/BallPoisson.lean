module

public import Harmonic.CarlesonExit
public import Harmonic.InteriorHarnack
import Harmonic.SupermeanExit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Poisson kernel for a Euclidean ball in three dimensions
-/

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian RealInnerProductSpace Topology

@[expose] public section

namespace Harmonic.BallPoisson

noncomputable section

/-- The radius-`R` ball Poisson kernel, with the sphere normalized to mass one. -/
def ballPoissonKernel (R : ℝ) (x ξ : Ambient 3) : ℝ :=
  (1 - ‖x‖ ^ 2 / R ^ 2) * (R / ‖x - ξ‖) ^ 3

theorem contDiffAt_ballPoissonKernel {R : ℝ} {x ξ : Ambient 3} {k : ℕ∞ω}
    (h : x ≠ ξ) : ContDiffAt ℝ k (fun y => ballPoissonKernel R y ξ) x := by
  have hNorm : ContDiffAt ℝ k (fun y : Ambient 3 => ‖y - ξ‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h)
  exact (contDiffAt_const.sub ((contDiffAt_id.norm_sq ℝ).div_const _)).mul
    ((contDiffAt_const.div hNorm (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).pow 3)

private def numerator (R : ℝ) (x : Ambient 3) : ℝ := R ^ 2 - ‖x‖ ^ 2

private def squaredDistance (ξ x : Ambient 3) : ℝ := ‖x - ξ‖ ^ 2

private def reducedKernel (R : ℝ) (ξ x : Ambient 3) : ℝ :=
  numerator R x * squaredDistance ξ x ^ (-(3 : ℝ) / 2)

private theorem squaredDistance_pos {x ξ : Ambient 3} (h : x ≠ ξ) :
    0 < squaredDistance ξ x := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))

private theorem hasFDerivAt_numerator (R : ℝ) (x : Ambient 3) :
    HasFDerivAt (numerator R) ((-2 : ℝ) • innerSL ℝ x) x := by
  unfold numerator
  rw [neg_smul, two_smul]
  simpa only [two_nsmul] using
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2))

private theorem hasFDerivAt_squaredDistance (ξ x : Ambient 3) :
    HasFDerivAt (squaredDistance ξ) ((2 : ℝ) • innerSL ℝ (x - ξ)) x := by
  unfold squaredDistance
  rw [two_smul]
  simpa only [id_eq, ContinuousLinearMap.comp_id, two_nsmul] using
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const ξ).norm_sq

private theorem hasFDerivAt_inner_direction (ξ v x : Ambient 3) :
    HasFDerivAt (fun y => ⟪y - ξ, v⟫_ℝ) (innerSL ℝ v) x := by
  have he : (fun y : Ambient 3 => ⟪y - ξ, v⟫_ℝ) = fun y => ⟪v, y⟫_ℝ - ⟪v, ξ⟫_ℝ :=
    funext fun y => by rw [real_inner_comm v (y - ξ), inner_sub_right]
  rw [he]
  exact ((innerSL ℝ v).hasFDerivAt (x := x)).sub_const ⟪v, ξ⟫_ℝ

private theorem contDiffAt_reducedKernel {R : ℝ} {x ξ : Ambient 3} {k : ℕ∞ω}
    (h : x ≠ ξ) : ContDiffAt ℝ k (reducedKernel R ξ) x := by
  have hN : ContDiffAt ℝ k (numerator R) x := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have hQ : ContDiffAt ℝ k (squaredDistance ξ) x := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact hN.mul (hQ.rpow_const_of_ne (squaredDistance_pos h).ne')

private theorem directional_reducedKernel {R : ℝ} {x ξ : Ambient 3}
    (h : x ≠ ξ) (v : Ambient 3) :
    fderiv ℝ (reducedKernel R ξ) x v =
      -2 * ⟪x, v⟫_ℝ * squaredDistance ξ x ^ (-(3 : ℝ) / 2) -
        3 * numerator R x * ⟪x - ξ, v⟫_ℝ * squaredDistance ξ x ^ (-(5 : ℝ) / 2) := by
  have hQ := (hasFDerivAt_squaredDistance ξ x).rpow_const
    (p := -(3 : ℝ) / 2) (Or.inl (squaredDistance_pos h).ne')
  rw [show -(3 : ℝ) / 2 - 1 = -5 / 2 by norm_num] at hQ
  rw [(show HasFDerivAt (reducedKernel R ξ) _ x from (hasFDerivAt_numerator R x).mul hQ).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  ring

private theorem mixed_second_reducedKernel {R : ℝ} {x ξ : Ambient 3} (h : x ≠ ξ)
    (v : Fin 2 → Ambient 3) :
    iteratedFDeriv ℝ 2 (reducedKernel R ξ) x v =
      -2 * ⟪v 0, v 1⟫_ℝ * squaredDistance ξ x ^ (-(3 : ℝ) / 2) +
      (6 * ⟪x, v 1⟫_ℝ * ⟪x - ξ, v 0⟫_ℝ + 6 * ⟪x, v 0⟫_ℝ * ⟪x - ξ, v 1⟫_ℝ -
        3 * numerator R x * ⟪v 0, v 1⟫_ℝ) * squaredDistance ξ x ^ (-(5 : ℝ) / 2) +
      15 * numerator R x * ⟪x - ξ, v 0⟫_ℝ * ⟪x - ξ, v 1⟫_ℝ *
        squaredDistance ξ x ^ (-(7 : ℝ) / 2) := by
  have hDiff : DifferentiableAt ℝ (fderiv ℝ (reducedKernel R ξ)) x :=
    ((contDiffAt_reducedKernel (R := R) (k := 2) h).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  rw [iteratedFDeriv_two_apply]
  rw [← show fderiv ℝ (fun y => fderiv ℝ (reducedKernel R ξ) y (v 1)) x (v 0) =
    fderiv ℝ (fderiv ℝ (reducedKernel R ξ)) x (v 0) (v 1) by
    rw [fderiv_clm_apply hDiff (differentiableAt_const (v 1))]
    simp]
  let D (y : Ambient 3) : ℝ :=
    -2 * ⟪y, v 1⟫_ℝ * squaredDistance ξ y ^ (-(3 : ℝ) / 2) -
      3 * numerator R y * ⟪y - ξ, v 1⟫_ℝ * squaredDistance ξ y ^ (-(5 : ℝ) / 2)
  have heq : (fun y => fderiv ℝ (reducedKernel R ξ) y (v 1)) =ᶠ[𝓝 x] D := by
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton
      (show x ∈ ({ξ} : Set (Ambient 3))ᶜ from h)] with y hy using directional_reducedKernel (R := R) hy (v 1)
  rw [heq.fderiv_eq]
  have hL₁ : HasFDerivAt (fun y => ⟪y, v 1⟫_ℝ) (innerSL ℝ (v 1)) x := by
    simpa using hasFDerivAt_inner_direction 0 (v 1) x
  have hL₂ := hasFDerivAt_inner_direction ξ (v 1) x
  have hQ₁ := (hasFDerivAt_squaredDistance ξ x).rpow_const
    (p := -(3 : ℝ) / 2) (Or.inl (squaredDistance_pos h).ne')
  have hQ₂ := (hasFDerivAt_squaredDistance ξ x).rpow_const
    (p := -(5 : ℝ) / 2) (Or.inl (squaredDistance_pos h).ne')
  rw [show -(3 : ℝ) / 2 - 1 = -5 / 2 by norm_num] at hQ₁
  rw [show -(5 : ℝ) / 2 - 1 = -7 / 2 by norm_num] at hQ₂
  have hD : HasFDerivAt D _ x :=
    ((hL₁.const_mul (-2)).mul hQ₁).sub
      ((((hasFDerivAt_numerator R x).const_mul 3).mul hL₂).mul hQ₂)
  rw [hD.fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Pi.mul_apply]
  rw [real_inner_comm (v 1) (v 0)]
  ring_nf

private theorem diagonal_reducedKernel {R : ℝ} {x ξ : Ambient 3}
    (h : x ≠ ξ) (v : Ambient 3) :
    iteratedFDeriv ℝ 2 (reducedKernel R ξ) x ![v, v] =
      -2 * ⟪v, v⟫_ℝ * squaredDistance ξ x ^ (-(3 : ℝ) / 2) +
      (12 * ⟪x, v⟫_ℝ * ⟪x - ξ, v⟫_ℝ - 3 * numerator R x * ⟪v, v⟫_ℝ) *
        squaredDistance ξ x ^ (-(5 : ℝ) / 2) +
      15 * numerator R x * ⟪x - ξ, v⟫_ℝ ^ 2 * squaredDistance ξ x ^ (-(7 : ℝ) / 2) := by
  rw [mixed_second_reducedKernel h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem laplacian_reducedKernel {R : ℝ} {x ξ : Ambient 3}
    (hξ : ‖ξ‖ = R) (h : x ≠ ξ) : Δ (reducedKernel R ξ) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [diagonal_reducedKernel h, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hB : ∑ i, ⟪b i, b i⟫_ℝ = 3 := by simp [b]
  have hQ : ∑ i, ⟪x - ξ, b i⟫_ℝ ^ 2 = squaredDistance ξ x :=
    b.sum_sq_inner_left _
  have hM : ∑ i, ⟪x, b i⟫_ℝ * ⟪x - ξ, b i⟫_ℝ = ⟪x, x - ξ⟫_ℝ := by
    simpa only [real_inner_comm (b _) (x - ξ)] using b.sum_inner_mul_inner x (x - ξ)
  simp_rw [mul_assoc (12 : ℝ), ← Finset.mul_sum, hB, hM, hQ]
  have h₁ : squaredDistance ξ x ^ (-(3 : ℝ) / 2) =
      squaredDistance ξ x ^ (-(5 : ℝ) / 2) * squaredDistance ξ x := by
    rw [← Real.rpow_add_one (squaredDistance_pos h).ne']
    norm_num
  have h₂ : squaredDistance ξ x ^ (-(7 : ℝ) / 2) * squaredDistance ξ x =
      squaredDistance ξ x ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_add_one (squaredDistance_pos h).ne']
    norm_num
  have hN : 2 * ⟪x, x - ξ⟫_ℝ = squaredDistance ξ x - numerator R x := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, squaredDistance, norm_sub_sq_real, numerator, hξ]
    ring
  rw [h₁]
  calc
    _ = 6 * (2 * ⟪x, x - ξ⟫_ℝ - squaredDistance ξ x + numerator R x) *
          squaredDistance ξ x ^ (-(5 : ℝ) / 2) := by
      linear_combination (15 * numerator R x) * h₂
    _ = 0 := by rw [hN]; ring

private theorem ballPoissonKernel_eq_smul (R : ℝ) (ξ : Ambient 3) :
    (fun y => ballPoissonKernel R y ξ) = R • reducedKernel R ξ := by
  ext x
  by_cases hR : R = 0
  · simp [hR, ballPoissonKernel]
  rw [ballPoissonKernel, Pi.smul_apply, smul_eq_mul, reducedKernel, numerator, squaredDistance]
  have hp : (‖x - ξ‖ ^ 2) ^ (-(3 : ℝ) / 2) = (‖x - ξ‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (‖x - ξ‖) 2, ← Real.rpow_mul (norm_nonneg _)]
    rw [show (↑(2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num,
      Real.rpow_neg (norm_nonneg _)]
    norm_num
  rw [hp, div_pow]
  field_simp

/-- The three-dimensional ball Poisson kernel is harmonic away from its boundary pole. -/
theorem laplacian_ballPoissonKernel {R : ℝ} {x ξ : Ambient 3}
    (hξ : ‖ξ‖ = R) (h : x ≠ ξ) : Δ (fun y => ballPoissonKernel R y ξ) x = 0 := by
  rw [ballPoissonKernel_eq_smul, laplacian_smul _ (contDiffAt_reducedKernel h),
    laplacian_reducedKernel hξ h, smul_zero]

private theorem unit_ballPoissonKernel_eq_centerKernel (ξ : Ambient 3) :
    (fun x => ballPoissonKernel 1 x ξ) = reducedKernel 1 ξ := by
  rw [ballPoissonKernel_eq_smul, one_smul]

/-- The third differential of the unit ball Poisson kernel at its center. -/
theorem iteratedFDeriv_three_ballPoissonKernel_center {ξ : Ambient 3} (hξ : ‖ξ‖ = 1)
    (v : Fin 3 → Ambient 3) :
    iteratedFDeriv ℝ 3 (fun x => ballPoissonKernel 1 x ξ) 0 v =
      105 * ⟪ξ, v 0⟫_ℝ * ⟪ξ, v 1⟫_ℝ * ⟪ξ, v 2⟫_ℝ -
        21 * (⟪ξ, v 0⟫_ℝ * ⟪v 1, v 2⟫_ℝ + ⟪ξ, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
          ⟪ξ, v 2⟫_ℝ * ⟪v 0, v 1⟫_ℝ) := by
  rw [unit_ballPoissonKernel_eq_centerKernel]
  have hξ0 : (0 : Ambient 3) ≠ ξ := by
    intro h
    rw [← h, norm_zero] at hξ
    norm_num at hξ
  have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (reducedKernel 1 ξ)) 0 :=
    (contDiffAt_reducedKernel (R := 1) (k := 3) hξ0).differentiableAt_iteratedFDeriv (by norm_num)
  rw [hDiff.iteratedFDeriv_succ_apply_left']
  let u : Fin 2 → Ambient 3 := Fin.tail v
  have hu0 : u 0 = v 1 := rfl
  have hu1 : u 1 = v 2 := rfl
  let D (x : Ambient 3) : ℝ :=
    -2 * ⟪u 0, u 1⟫_ℝ * squaredDistance ξ x ^ (-(3 : ℝ) / 2) +
    (6 * ⟪x, u 1⟫_ℝ * ⟪x - ξ, u 0⟫_ℝ + 6 * ⟪x, u 0⟫_ℝ * ⟪x - ξ, u 1⟫_ℝ -
      3 * numerator 1 x * ⟪u 0, u 1⟫_ℝ) * squaredDistance ξ x ^ (-(5 : ℝ) / 2) +
    15 * numerator 1 x * ⟪x - ξ, u 0⟫_ℝ * ⟪x - ξ, u 1⟫_ℝ *
      squaredDistance ξ x ^ (-(7 : ℝ) / 2)
  have heq : (fun x => iteratedFDeriv ℝ 2 (reducedKernel 1 ξ) x (Fin.tail v)) =ᶠ[𝓝 0] D := by
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton
      (show (0 : Ambient 3) ∈ ({ξ} : Set (Ambient 3))ᶜ from hξ0)] with x hx
      using mixed_second_reducedKernel hx u
  rw [heq.fderiv_eq]
  have hL (a : Ambient 3) :
      HasFDerivAt (fun y => ⟪y, a⟫_ℝ) (innerSL ℝ a) 0 := by
    simpa using hasFDerivAt_inner_direction 0 a 0
  have hM (a : Ambient 3) := hasFDerivAt_inner_direction ξ a 0
  have hQ (p : ℝ) := (hasFDerivAt_squaredDistance ξ 0).rpow_const
    (p := p) (Or.inl (squaredDistance_pos hξ0).ne')
  have hN := hasFDerivAt_numerator 1 0
  have hD : HasFDerivAt D _ 0 :=
    (((hQ (-(3 : ℝ) / 2)).const_mul (-2 * ⟪u 0, u 1⟫_ℝ)).add
      (((((hL (u 1)).const_mul 6).mul (hM (u 0))).add
        (((hL (u 0)).const_mul 6).mul (hM (u 1)))).sub
        ((hN.const_mul 3).mul_const ⟪u 0, u 1⟫_ℝ) |>.mul (hQ (-(5 : ℝ) / 2)))).add
      ((((hN.const_mul 15).mul (hM (u 0))).mul (hM (u 1))).mul (hQ (-(7 : ℝ) / 2)))
  rw [hD.fderiv]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Pi.mul_apply,
    squaredDistance, numerator, zero_sub, norm_neg, hξ, one_pow, Real.one_rpow, norm_zero,
    Pi.add_apply, Pi.sub_apply, inner_zero_left, inner_neg_left, sub_zero,
    hu0, hu1, mul_zero, zero_mul, add_zero, zero_add]
  rw [real_inner_comm (v 1) (v 0), real_inner_comm (v 2) (v 0)]
  ring_nf

private theorem zero_ne_pole_of_norm_eq_one {ξ : Ambient 3} (hξ : ‖ξ‖ = 1) :
    (0 : Ambient 3) ≠ ξ := by
  intro h
  rw [← h, norm_zero] at hξ
  norm_num at hξ

theorem norm_iteratedFDeriv_zero_ballPoissonKernel_center {ξ : Ambient 3} (hξ : ‖ξ‖ = 1) :
    ‖iteratedFDeriv ℝ 0 (fun x => ballPoissonKernel 1 x ξ) 0‖ = 1 := by
  rw [norm_iteratedFDeriv_zero]
  simp [ballPoissonKernel, hξ]

theorem norm_iteratedFDeriv_one_ballPoissonKernel_center_le {ξ : Ambient 3} (hξ : ‖ξ‖ = 1) :
    ‖iteratedFDeriv ℝ 1 (fun x => ballPoissonKernel 1 x ξ) 0‖ ≤ 3 := by
  rw [unit_ballPoissonKernel_eq_centerKernel]
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  rw [iteratedFDeriv_one_apply, directional_reducedKernel (zero_ne_pole_of_norm_eq_one hξ),
    Fin.prod_univ_one]
  simp [squaredDistance, numerator, hξ, norm_mul]
  simpa [hξ, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) ξ (v 0)

theorem norm_iteratedFDeriv_two_ballPoissonKernel_center_le {ξ : Ambient 3} (hξ : ‖ξ‖ = 1) :
    ‖iteratedFDeriv ℝ 2 (fun x => ballPoissonKernel 1 x ξ) 0‖ ≤ 20 := by
  rw [unit_ballPoissonKernel_eq_centerKernel]
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  have hformula : iteratedFDeriv ℝ 2 (reducedKernel 1 ξ) 0 v =
      (-5 : ℝ) * ⟪v 0, v 1⟫_ℝ + 15 * ⟪ξ, v 0⟫_ℝ * ⟪ξ, v 1⟫_ℝ := by
    rw [mixed_second_reducedKernel (zero_ne_pole_of_norm_eq_one hξ)]
    simp [squaredDistance, numerator, hξ]
    ring_nf
  have hL (i : Fin 2) : ‖⟪ξ, v i⟫_ℝ‖ ≤ ‖v i‖ := by
    simpa [hξ] using norm_inner_le_norm (𝕜 := ℝ) ξ (v i)
  rw [hformula, Fin.prod_univ_two]
  calc
    _ ≤ ‖(-5 : ℝ) * ⟪v 0, v 1⟫_ℝ‖ + ‖15 * ⟪ξ, v 0⟫_ℝ * ⟪ξ, v 1⟫_ℝ‖ := norm_add_le _ _
    _ ≤ 5 * (‖v 0‖ * ‖v 1‖) + 15 * ‖v 0‖ * ‖v 1‖ := by
      simp only [norm_mul, norm_neg, Real.norm_ofNat]
      gcongr
      · exact norm_inner_le_norm (𝕜 := ℝ) (v 0) (v 1)
      · exact hL 0
      · exact hL 1
    _ = _ := by ring

/-- The Euclidean tensor norm bound at the center for the third differential. -/
theorem norm_iteratedFDeriv_three_ballPoissonKernel_center_le {ξ : Ambient 3} (hξ : ‖ξ‖ = 1) :
    ‖iteratedFDeriv ℝ 3 (fun x => ballPoissonKernel 1 x ξ) 0‖ ≤ 168 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  let P := ‖v 0‖ * ‖v 1‖ * ‖v 2‖
  have hL (i : Fin 3) : ‖⟪ξ, v i⟫_ℝ‖ ≤ ‖v i‖ := by
    simpa [hξ] using norm_inner_le_norm (𝕜 := ℝ) ξ (v i)
  have hterm (i j k : Fin 3) :
      ‖⟪ξ, v i⟫_ℝ * ⟪v j, v k⟫_ℝ‖ ≤ ‖v i‖ * (‖v j‖ * ‖v k‖) := by
    rw [norm_mul]
    exact mul_le_mul (hL i) (norm_inner_le_norm (𝕜 := ℝ) (v j) (v k))
      (norm_nonneg _) (norm_nonneg _)
  have hu : ‖⟪ξ, v 0⟫_ℝ * ⟪v 1, v 2⟫_ℝ‖ ≤ P :=
    (hterm 0 1 2).trans_eq (by dsimp [P]; ring)
  have hv : ‖⟪ξ, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ‖ ≤ P :=
    (hterm 1 0 2).trans_eq (by dsimp [P]; ring)
  have hw : ‖⟪ξ, v 2⟫_ℝ * ⟪v 0, v 1⟫_ℝ‖ ≤ P :=
    (hterm 2 0 1).trans_eq (by dsimp [P]; ring)
  have hsum :
      ‖⟪ξ, v 0⟫_ℝ * ⟪v 1, v 2⟫_ℝ + ⟪ξ, v 1⟫_ℝ * ⟪v 0, v 2⟫_ℝ +
        ⟪ξ, v 2⟫_ℝ * ⟪v 0, v 1⟫_ℝ‖ ≤ P + P + P :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) hw)
  have hprod : ‖105 * ⟪ξ, v 0⟫_ℝ * ⟪ξ, v 1⟫_ℝ * ⟪ξ, v 2⟫_ℝ‖ ≤ 105 * P := by
    simp only [norm_mul, Real.norm_ofNat, P]
    calc
      _ ≤ 105 * ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by
        gcongr
        · exact hL 0
        · exact hL 1
        · exact hL 2
      _ = _ := by ring
  rw [iteratedFDeriv_three_ballPoissonKernel_center hξ, Fin.prod_univ_three]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 105 * P + 21 * (P + P + P) := by
      refine add_le_add hprod ?_
      rw [norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by dsimp [P]; ring


/-- The Euclidean tensor norm of each center differential through order three is at most 168. -/
theorem norm_iteratedFDeriv_ballPoissonKernel_center_le {ξ : Ambient 3} (hξ : ‖ξ‖ = 1)
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun x => ballPoissonKernel 1 x ξ) 0‖ ≤ 168 := by
  interval_cases k
  · rw [norm_iteratedFDeriv_zero_ballPoissonKernel_center hξ]
    norm_num
  · exact (norm_iteratedFDeriv_one_ballPoissonKernel_center_le hξ).trans (by norm_num)
  · exact (norm_iteratedFDeriv_two_ballPoissonKernel_center_le hξ).trans (by norm_num)
  · exact norm_iteratedFDeriv_three_ballPoissonKernel_center_le hξ

private theorem measurable_centerSphere_zero (r : ℝ) :
    Measurable (centerSphere (0 : Ambient 3) r) := by
  have hc : Continuous (fun z : UnitSphere 3 ↦ r • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul r
  have he : centerSphere (0 : Ambient 3) r = fun z : UnitSphere 3 ↦ r • (z : Ambient 3) :=
    funext fun z ↦ by
      change (0 : Ambient 3) + r • (z : Ambient 3) = r • (z : Ambient 3)
      exact zero_add _
  rw [he]
  exact hc.measurable

theorem unitSphereProbability_three :
    IsProbabilityMeasure (unitSphereProbability 3) := by
  have h := harmonicMeasure_ball_center_eq_map_unitSphereProbability (by decide : 0 < 3)
    (0 : Ambient 3) (r := 1) zero_lt_one
  refine (Measure.isProbabilityMeasure_map_iff (measurable_centerSphere_zero 1).aemeasurable).1 ?_
  rw [← h]
  exact harmonicMeasure_isProbabilityMeasure (by decide) _ isOpen_ball isBounded_ball

private theorem integral_centerSphere_eq_of_laplacian_zero {f : Ambient 3 → ℝ} (hf : Measurable f)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hC : ContDiffOn ℝ 3 f (ball 0 R)) (hL : ∀ x ∈ ball 0 R, (Δ f) x = 0) :
    (∫ z : UnitSphere 3, f (r • (z : Ambient 3)) ∂unitSphereProbability 3) = f 0 := by
  have hs : closure (ball (0 : Ambient 3) r) ⊆ ball 0 R :=
    fun _ hy ↦ mem_ball.2 ((mem_closedBall.1 (closure_ball_subset_closedBall hy)).trans_lt hrR)
  have hsub := subset_closure.trans hs
  have hge := integral_harmonicMeasure_le_of_laplacian_nonpos (by decide : 0 < 3)
    (0 : Ambient 3) isOpen_ball isBounded_ball (mem_ball_self hr) isOpen_ball hs hC
    (fun x hx ↦ (hL x (hsub hx)).le)
  have hle := integral_harmonicMeasure_le_of_laplacian_nonpos (by decide : 0 < 3)
    (0 : Ambient 3) isOpen_ball isBounded_ball (mem_ball_self hr) isOpen_ball hs hC.neg
    (fun x hx ↦ by
      change (Δ (-f)) x ≤ 0
      rw [InnerProductSpace.laplacian_neg]
      change -((Δ f) x) ≤ 0
      rw [hL x (hsub hx), neg_zero])
  change (∫ x, -f x ∂harmonicMeasure (ball 0 r) 0) ≤ -f 0 at hle
  rw [integral_neg] at hle
  have hMean : (∫ x, f x ∂harmonicMeasure (ball 0 r) 0) = f 0 :=
    le_antisymm hge (neg_le_neg_iff.mp hle)
  rw [harmonicMeasure_ball_center_eq_map_unitSphereProbability (by decide : 0 < 3) _ hr,
    integral_map (measurable_centerSphere_zero r).aemeasurable hf.aestronglyMeasurable] at hMean
  simpa only [centerSphere, zero_add] using hMean

private theorem ballPoissonKernel_swap_sphere_directions (r R : ℝ) (u v : UnitSphere 3) :
    ballPoissonKernel R (r • (u : Ambient 3)) (R • (v : Ambient 3)) =
      ballPoissonKernel R (r • (v : Ambient 3)) (R • (u : Ambient 3)) := by
  have hu := mem_sphere_zero_iff_norm.1 u.property
  have hv := mem_sphere_zero_iff_norm.1 v.property
  have hd : ‖r • (u : Ambient 3) - R • (v : Ambient 3)‖ =
      ‖r • (v : Ambient 3) - R • (u : Ambient 3)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [norm_sub_sq_real, norm_smul, hu, hv, mul_one,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (v : Ambient 3) (u : Ambient 3)]
  simp only [ballPoissonKernel, norm_smul, hu, hv, mul_one, hd]

private theorem ballPoissonKernel_zero {R : ℝ} (hR : 0 < R) (u : UnitSphere 3) :
    ballPoissonKernel R 0 (R • (u : Ambient 3)) = 1 := by
  have hnorm : ‖R • (u : Ambient 3)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 u.property, mul_one]
  simp [ballPoissonKernel, hnorm, hR.ne']

/-- The three-dimensional ball Poisson kernel has mass one against normalized surface measure. -/
theorem integral_ballPoissonKernel {R : ℝ} (hR : 0 < R) {x : Ambient 3} (hx : x ∈ ball 0 R) :
    (∫ z : UnitSphere 3, ballPoissonKernel R x (R • (z : Ambient 3))
      ∂unitSphereProbability 3) = 1 := by
  by_cases hx0 : x = 0
  · subst x
    let := unitSphereProbability_three
    simp [ballPoissonKernel_zero hR]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  have hrR : r < R := by simpa [dist_zero_right] using mem_ball.1 hx
  let u : UnitSphere 3 := ⟨r⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
  have hxu : x = r • (u : Ambient 3) := by
    change x = r • (r⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let ξ : Ambient 3 := R • (u : Ambient 3)
  have hξ : ‖ξ‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 u.property, mul_one]
  have hne (y : Ambient 3) (hy : y ∈ ball 0 R) : y ≠ ξ := by
    intro heq
    have hyR : ‖y‖ < R := by simpa [dist_zero_right] using mem_ball.1 hy
    rw [heq, hξ] at hyR
    exact (lt_irrefl R) hyR
  let f := fun y ↦ ballPoissonKernel R y ξ
  have hf : Measurable f := by
    dsimp only [f, ballPoissonKernel]
    fun_prop
  calc
    _ = ∫ z : UnitSphere 3, f (r • (z : Ambient 3)) ∂unitSphereProbability 3 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z ↦ by
        conv_lhs => rw [hxu]
        exact ballPoissonKernel_swap_sphere_directions r R u z)
    _ = f 0 := integral_centerSphere_eq_of_laplacian_zero hf hr hrR
      (fun y hy ↦ (contDiffAt_ballPoissonKernel (hne y hy)).contDiffWithinAt)
      (fun y hy ↦ laplacian_ballPoissonKernel hξ (hne y hy))
    _ = 1 := ballPoissonKernel_zero hR u


/-- Poisson integral of sphere data with respect to normalized surface measure. -/
def ballPoissonIntegral (R : ℝ) (f : Ambient 3 → ℝ) (x : Ambient 3) : ℝ :=
  ∫ z : UnitSphere 3, ballPoissonKernel R x (R • (z : Ambient 3)) * f (R • (z : Ambient 3))
    ∂unitSphereProbability 3

/-- The Poisson integral converges to continuous boundary data at every point of the sphere. -/
theorem tendsto_ballPoissonIntegral_boundary {R : ℝ} (hR : 0 < R) (f : Ambient 3 → ℝ) (hf : Continuous f)
    {x₀ : Ambient 3} (hx₀ : x₀ ∈ sphere 0 R) :
    Tendsto (ballPoissonIntegral R f) (𝓝[ball 0 R] x₀) (𝓝 (f x₀)) := by
  let := unitSphereProbability_three
  let μ := unitSphereProbability 3
  let g (z : UnitSphere 3) := f (R • (z : Ambient 3)) - f x₀
  have hScale : Continuous (fun z : UnitSphere 3 ↦ R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  have hg : Continuous g := (hf.comp hScale).sub continuous_const
  have hξ (z : UnitSphere 3) : ‖R • (z : Ambient 3)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 z.property, mul_one]
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨d, hd⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let B := max d 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBound (z : UnitSphere 3) : ‖g z‖ ≤ B := (hd z (mem_univ _)).trans (le_max_left _ _)
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (by positivity)
  let T (x : Ambient 3) := B * ((1 - ‖x‖ ^ 2 / R ^ 2) * (R / (δ / 2)) ^ 3)
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hT₀ : T x₀ = 0 := by
    unfold T
    simp [mem_sphere_zero_iff_norm.1 hx₀, hR.ne']
  obtain ⟨δ', hδ', hTsmall⟩ := Metric.continuousAt_iff.1 hT.continuousAt (ε / 2) (by positivity)
  refine ⟨min (δ / 2) δ', lt_min (by positivity) hδ', fun x hx hxx₀ ↦ ?_⟩
  have hnx : ‖x‖ < R := by simpa [dist_zero_right] using mem_ball.1 hx
  have hN : 0 ≤ 1 - ‖x‖ ^ 2 / R ^ 2 := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).2 (by
      simpa using pow_le_pow_left₀ (norm_nonneg x) hnx.le 2)
  have hTnonneg : 0 ≤ T x := mul_nonneg hB (mul_nonneg hN (by positivity))
  have hTlt : T x < ε / 2 := by
    have h := hTsmall ((lt_min_iff.1 hxx₀).2)
    simpa [hT₀, Real.dist_eq, abs_of_nonneg hTnonneg] using h
  let K (z : UnitSphere 3) := ballPoissonKernel R x (R • (z : Ambient 3))
  have hK (z : UnitSphere 3) : 0 ≤ K z := mul_nonneg hN (by positivity)
  have hdpos (z : UnitSphere 3) : 0 < ‖x - R • (z : Ambient 3)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := congrArg norm (sub_eq_zero.mp hz)
    rw [hξ] at he
    exact hnx.ne he
  have hKd : Continuous (fun z : UnitSphere 3 ↦ ‖x - R • (z : Ambient 3)‖) :=
    (continuous_const.sub hScale).norm
  have hKc : Continuous K :=
    continuous_const.mul ((continuous_const.div hKd fun z ↦ (hdpos z).ne').pow 3)
  have hKi : Integrable K μ := hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hKfi : Integrable (fun z : UnitSphere 3 ↦ K z * f (R • (z : Ambient 3))) μ :=
    (hKc.mul (hf.comp hScale)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKgi : Integrable (fun z ↦ K z * g z) μ :=
    (hKc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKMass : ∫ z, K z ∂μ = 1 := integral_ballPoissonKernel hR hx
  have hMean : (∫ z, K z * f (R • (z : Ambient 3)) ∂μ) - f x₀ =
      ∫ z, K z * g z ∂μ := by
    simp only [g, mul_sub, integral_sub hKfi (hKi.mul_const _), integral_mul_const, hKMass, one_mul]
  simp only [ballPoissonIntegral]
  rw [Real.dist_eq, hMean, ← Real.norm_eq_abs]
  have hPoint (z : UnitSphere 3) : ‖K z * g z‖ ≤ (ε / 2) * K z + T x := by
    rw [norm_mul, Real.norm_of_nonneg (hK z)]
    by_cases hz : dist (R • (z : Ambient 3)) x₀ < δ
    · calc
        _ ≤ K z * (ε / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (hK z)
          simpa only [g, Real.dist_eq, Real.norm_eq_abs] using (hNear hz).le
        _ ≤ _ := by rw [mul_comm (K z)]; exact le_add_of_nonneg_right hTnonneg
    · have hz' := le_of_not_gt hz
      have hDist := dist_triangle (R • (z : Ambient 3)) x x₀
      rw [dist_comm (R • (z : Ambient 3)) x, dist_eq_norm x (R • (z : Ambient 3))] at hDist
      have hFar : δ / 2 ≤ ‖x - R • (z : Ambient 3)‖ := by linarith [(lt_min_iff.1 hxx₀).1]
      have hSmall : K z ≤ (1 - ‖x‖ ^ 2 / R ^ 2) * (R / (δ / 2)) ^ 3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hR.le (by positivity) hFar) 3) hN
      calc
        _ ≤ K z * B := mul_le_mul_of_nonneg_left (hBound z) (hK z)
        _ ≤ T x := by
          dsimp only [T]
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_right hSmall hB
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) (hK z))
  have hEst := integral_mono (hKgi.norm) ((hKi.const_mul (ε / 2)).add (integrable_const (T x))) hPoint
  change (∫ z, ‖K z * g z‖ ∂μ) ≤ ∫ z, (ε / 2) * K z + T x ∂μ at hEst
  rw [integral_add (hKi.const_mul (ε / 2)) (integrable_const (T x)), integral_const_mul,
    hKMass, mul_one, integral_const, probReal_univ, one_smul] at hEst
  exact ((norm_integral_le_integral_norm _).trans hEst).trans_lt (by linarith)


/-- A radius-`R` Poisson integral has stopped mean on each strictly smaller concentric ball. -/
theorem integral_harmonicMeasure_ballPoissonIntegral
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {p : Ambient 3} (hp : p ∈ ball 0 r)
    {f : Ambient 3 → ℝ} (hf : Continuous f) :
    (∫ x, ballPoissonIntegral R f x ∂harmonicMeasure (ball 0 r) p) =
      ballPoissonIntegral R f p := by
  let μ := harmonicMeasure (ball (0 : Ambient 3) r) p
  let σ := unitSphereProbability 3
  let ξ : UnitSphere 3 → Ambient 3 := fun z ↦ R • (z : Ambient 3)
  have hn : 0 < (3 : ℕ) := by decide
  have hR : 0 < R := hr.trans hrR
  have hξ : Continuous ξ := continuous_subtype_val.const_smul R
  have hξnorm (z : UnitSphere 3) : ‖ξ z‖ = R := by
    rw [show ξ z = R • (z : Ambient 3) from rfl, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.1 z.property, mul_one]
  have hne {x : Ambient 3} (hx : x ∈ ball 0 R) (z : UnitSphere 3) : x ≠ ξ z := by
    have hxR : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    rintro rfl
    exact (lt_irrefl R) ((hξnorm z) ▸ hxR)
  have hCl : closure (ball (0 : Ambient 3) r) ⊆ ball 0 R :=
    fun _ hx ↦ mem_ball.2 ((mem_closedBall.1 (closure_ball_subset_closedBall hx)).trans_lt hrR)
  have hMean (z : UnitSphere 3) : (∫ x, ballPoissonKernel R x (ξ z) ∂μ) = ballPoissonKernel R p (ξ z) := by
    let k := fun x ↦ ballPoissonKernel R x (ξ z)
    have hk : ContDiffOn ℝ 3 k (ball 0 R) :=
      fun _ hx ↦ (contDiffAt_ballPoissonKernel (hne hx z)).contDiffWithinAt
    have hLap (x : Ambient 3) (hx : x ∈ ball 0 r) : (Δ k) x = 0 :=
      laplacian_ballPoissonKernel (hξnorm z) (hne (hCl (subset_closure hx)) z)
    have hUpper := integral_harmonicMeasure_le_of_laplacian_nonpos hn p
      isOpen_ball isBounded_ball hp isOpen_ball hCl hk (fun x hx ↦ (hLap x hx).le)
    have hLower := integral_harmonicMeasure_le_of_laplacian_nonpos hn p
      isOpen_ball isBounded_ball hp isOpen_ball hCl hk.neg (fun x hx ↦ by
        change (Δ (-k)) x ≤ 0
        rw [InnerProductSpace.laplacian_neg]
        change -((Δ k) x) ≤ 0
        rw [hLap x hx, neg_zero])
    change (∫ x, -k x ∂μ) ≤ -k p at hLower
    rw [integral_neg] at hLower
    exact le_antisymm hUpper (neg_le_neg_iff.mp hLower)
  let S : Set (Ambient 3 × UnitSphere 3) := closedBall (0 : Ambient 3) r ×ˢ univ
  let g := fun (q : Ambient 3 × UnitSphere 3) ↦ ballPoissonKernel R q.1 (ξ q.2) * f (ξ q.2)
  have hS : IsCompact S := by
    let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact (isCompact_closedBall _ _).prod isCompact_univ
  have hg : ContinuousOn g S := by
    intro q hq
    have hDen : ‖q.1 - ξ q.2‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      exact hne (mem_ball.2 ((mem_closedBall.1 hq.1).trans_lt hrR)) q.2
    have ha : Continuous fun w : Ambient 3 × UnitSphere 3 ↦ (1 - ‖w.1‖ ^ 2 / R ^ 2) := by
      fun_prop
    have hb : Continuous fun w : Ambient 3 × UnitSphere 3 ↦ ‖w.1 - ξ w.2‖ :=
      (continuous_fst.sub (hξ.comp continuous_snd)).norm
    have hc : Continuous fun w : Ambient 3 × UnitSphere 3 ↦ f (ξ w.2) :=
      hf.comp (hξ.comp continuous_snd)
    simp only [g, ballPoissonKernel]
    exact ((ha.continuousAt.mul ((continuousAt_const.div hb.continuousAt hDen).pow 3)).mul
      hc.continuousAt).continuousWithinAt
  let : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure hn p
    isOpen_ball isBounded_ball
  let : IsProbabilityMeasure σ := unitSphereProbability_three
  have hNull : μ (closedBall (0 : Ambient 3) r)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr
      (frontier_subset_closure.trans closure_ball_subset_closedBall))
      (harmonicMeasure_frontier_compl isOpen_ball hp)
  have hSae : ∀ᵐ q ∂μ.prod σ, q ∈ S := by
    apply ae_iff.2
    change (μ.prod σ) ((closedBall (0 : Ambient 3) r) ×ˢ (univ : Set (UnitSphere 3)))ᶜ = 0
    have he : (closedBall (0 : Ambient 3) r ×ˢ (univ : Set (UnitSphere 3)))ᶜ =
        (closedBall (0 : Ambient 3) r)ᶜ ×ˢ (univ : Set (UnitSphere 3)) := by
      simp only [prod_univ, preimage_compl]
    rw [he, Measure.prod_prod, hNull, zero_mul]
  have hI : Integrable g (μ.prod σ) := by
    have hOn := hg.integrableOn_compact (μ := μ.prod σ) hS
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSae] at hOn
  change (∫ x, (∫ z, g (x, z) ∂σ) ∂μ) = ∫ z, g (p, z) ∂σ
  calc
    _ = ∫ z, (∫ x, g (x, z) ∂μ) ∂σ :=
      integral_integral_swap (f := fun x z ↦ g (x, z)) hI
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        change (∫ x, ballPoissonKernel R x (ξ z) * f (ξ z) ∂μ) = ballPoissonKernel R p (ξ z) * f (ξ z)
        rw [integral_mul_const, hMean]


/-- A bounded interior function with the stopped mean on smaller concentric balls has
Brownian exit representation for its pointwise boundary limits on the full ball. -/
private theorem eq_integral_harmonicMeasure_of_smaller_ball_means {R : ℝ} {p : Ambient 3} (hp : p ∈ ball 0 R)
    {u f : Ambient 3 → ℝ} (hu : Measurable u) (hf : Measurable f)
    {B : ℝ} (hBound : ∀ x ∈ ball (0 : Ambient 3) R, ‖u x‖ ≤ B)
    (hBoundary : ∀ ξ ∈ sphere (0 : Ambient 3) R,
      Tendsto u (𝓝[ball 0 R] ξ) (𝓝 (f ξ)))
    (hMean : ∀ r, 0 < r → r < R → p ∈ ball (0 : Ambient 3) r →
      u p = ∫ y, u y ∂harmonicMeasure (ball 0 r) p) :
    u p = ∫ y, f y ∂harmonicMeasure (ball 0 R) p := by
  let gap := R - ‖p‖
  have hpR : ‖p‖ < R := by simpa only [dist_zero_right] using mem_ball.1 hp
  have hgap : 0 < gap := sub_pos.mpr hpR
  have hR : 0 < R := (norm_nonneg p).trans_lt hpR
  let r (j : ℕ) := R - gap / ((j : ℝ) + 2)
  let stage (j : ℕ) := ball (0 : Ambient 3) (r j)
  have hr (j : ℕ) : r j < R := sub_lt_self _ (div_pos hgap (by positivity))
  have hpr (j : ℕ) : ‖p‖ < r j := by
    have hHalf : gap / ((j : ℝ) + 2) < gap := by
      apply (div_lt_iff₀ (by positivity)).2
      have hj : 1 < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hj hgap
    dsimp only [r, gap] at hHalf ⊢
    linarith
  have hpStage (j : ℕ) : p ∈ stage j := mem_ball.2 (by simpa only [dist_zero_right] using hpr j)
  have hs : ∀ j, stage j ⊆ ball 0 R := fun j ↦ ball_subset_ball (hr j).le
  have hmono : Monotone stage := by
    intro j k hjk
    apply ball_subset_ball
    exact sub_le_sub_left
      (div_le_div_of_nonneg_left hgap.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 2)) _
  have hUnion : (⋃ j, stage j) = ball 0 R := by
    refine subset_antisymm (iUnion_subset hs) ?_
    intro x hx
    have hxR : ‖x‖ < R := by simpa only [dist_zero_right] using mem_ball.1 hx
    obtain ⟨j, hj⟩ := exists_nat_gt (gap / (R - ‖x‖))
    have hn : gap < (R - ‖x‖) * ((j : ℝ) + 2) := by
      rw [mul_comm]
      apply (div_lt_iff₀ (sub_pos.mpr hxR)).1
      exact hj.trans (by linarith)
    have hi : gap / ((j : ℝ) + 2) < R - ‖x‖ := (div_lt_iff₀ (by positivity)).2 hn
    refine mem_iUnion.2 ⟨j, mem_ball.2 ?_⟩
    rw [dist_zero_right]
    dsimp only [r]
    linarith
  let law := euclideanWiener 3 p
  have hFin : ∀ᵐ path ∂law, exitTime (ball 0 R) path ≠ ⊤ :=
    euclideanWiener_ae_finiteExit (by decide) p isBounded_ball
  have hStageFin (j : ℕ) : ∀ᵐ path ∂law, exitTime (stage j) path ≠ ⊤ :=
    hFin.mono fun path h ↦ ne_top_of_le_ne_top h (exitTime_mono_domain (hs j) path)
  have hPathWithin (path : Path (Ambient 3)) (hStart : path 0 = p)
      (hFinite : exitTime (ball 0 R) path ≠ ⊤) (j : ℕ) : exitPoint (stage j) path ∈ ball 0 R := by
    have hx := exitPoint_mem_frontier (show IsOpen (stage j) from isOpen_ball)
      (hStart.symm ▸ hpStage j) (ne_top_of_le_ne_top hFinite (exitTime_mono_domain (hs j) path))
    exact mem_ball.2 ((mem_closedBall.1
      (closure_ball_subset_closedBall (frontier_subset_closure hx))).trans_lt (hr j))
  have hIntegral (D : Set (Ambient 3)) (hD : IsOpen D)
      (hDfinite : ∀ᵐ path ∂law, exitTime D path ≠ ⊤) (g : Ambient 3 → ℝ) (hg : Measurable g) :
      (∫ y, g y ∂harmonicMeasure D p) = ∫ path, g (exitPoint D path) ∂law := by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit law D hDfinite]
    exact integral_map (measurable_exitPoint hD).aemeasurable hg.aestronglyMeasurable
  have hLim : Tendsto (fun j ↦ ∫ path, u (exitPoint (stage j) path) ∂law) atTop
      (𝓝 (∫ path, f (exitPoint (ball 0 R) path) ∂law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    · intro j
      exact (hu.comp (measurable_exitPoint isOpen_ball)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [euclideanWiener_ae_start p, hFin] with path hStart hFinite
      exact hBound _ (hPathWithin path hStart hFinite j)
    · filter_upwards [euclideanWiener_ae_start p, hFin] with path hStart hFinite
      have hLimit := tendsto_exitPoint_iUnion (fun _ ↦ isOpen_ball : ∀ j, IsOpen (stage j))
        hmono path (hUnion.symm ▸ hFinite)
      rw [hUnion] at hLimit
      have hξ := exitPoint_mem_frontier isOpen_ball (hStart.symm ▸ hp) hFinite
      rw [frontier_ball _ hR.ne'] at hξ
      exact (hBoundary _ hξ).comp (tendsto_nhdsWithin_iff.2
        ⟨hLimit, Eventually.of_forall (hPathWithin path hStart hFinite)⟩)
  have hConst (j : ℕ) : (∫ path, u (exitPoint (stage j) path) ∂law) = u p := by
    rw [← hIntegral (stage j) isOpen_ball (hStageFin j) u hu]
    exact (hMean (r j) ((norm_nonneg p).trans_lt (hpr j)) (hr j) (hpStage j)).symm
  simp only [hConst] at hLim
  rw [hIntegral (ball 0 R) isOpen_ball hFin f hf]
  exact tendsto_nhds_unique tendsto_const_nhds hLim


private theorem measurable_ballPoissonIntegral {f : Ambient 3 → ℝ} (hf : Measurable f)
    (R : ℝ) : Measurable (ballPoissonIntegral R f) := by
  let := unitSphereProbability_three
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (ν := unitSphereProbability 3)
  apply Measurable.stronglyMeasurable
  dsimp only [Function.uncurry, ballPoissonKernel]
  fun_prop

/-- The ball Poisson kernel is nonnegative at every interior point. -/
theorem ballPoissonKernel_nonneg {R : ℝ} {p : Ambient 3} (hp : p ∈ ball 0 R)
    (ξ : Ambient 3) : 0 ≤ ballPoissonKernel R p ξ := by
  have hnp : ‖p‖ < R := by simpa only [dist_zero_right] using mem_ball.1 hp
  have hR : 0 < R := (norm_nonneg p).trans_lt hnp
  have hN : 0 ≤ 1 - ‖p‖ ^ 2 / R ^ 2 :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by
      simpa using pow_le_pow_left₀ (norm_nonneg p) hnp.le 2))
  exact mul_nonneg hN (by positivity)

theorem continuous_ballPoissonKernel_scale {R : ℝ} (hR : 0 < R) {p : Ambient 3}
    (hp : p ∈ ball 0 R) :
    Continuous (fun z : UnitSphere 3 => ballPoissonKernel R p (R • (z : Ambient 3))) := by
  have hScale : Continuous (fun z : UnitSphere 3 => R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  have hnp : ‖p‖ < R := by simpa only [dist_zero_right] using mem_ball.1 hp
  have hdne (z : UnitSphere 3) : ‖p - R • (z : Ambient 3)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    have he := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 z.property,
      mul_one] at he
    exact hnp.ne he
  exact continuous_const.mul
    ((continuous_const.div ((continuous_const.sub hScale).norm) hdne).pow 3)

private theorem norm_ballPoissonIntegral_le {R : ℝ} (hR : 0 < R) {p : Ambient 3}
    (hp : p ∈ ball 0 R) {f : Ambient 3 → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ ξ ∈ sphere (0 : Ambient 3) R, ‖f ξ‖ ≤ M) :
    ‖ballPoissonIntegral R f p‖ ≤ M := by
  let μ := unitSphereProbability 3
  let ξ (z : UnitSphere 3) : Ambient 3 := R • (z : Ambient 3)
  let K (z : UnitSphere 3) := ballPoissonKernel R p (ξ z)
  have hScale : Continuous ξ := continuous_subtype_val.const_smul R
  have hξ (z : UnitSphere 3) : ‖ξ z‖ = R := by
    rw [show ξ z = R • (z : Ambient 3) from rfl, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.1 z.property, mul_one]
  have hK (z : UnitSphere 3) : 0 ≤ K z := ballPoissonKernel_nonneg hp _
  have hKc : Continuous K := continuous_ballPoissonKernel_scale hR hp
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hKi : Integrable K μ :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKfi : Integrable (fun z ↦ K z * f (ξ z)) μ :=
    (hKc.mul (hf.comp hScale)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKMass : ∫ z, K z ∂μ = 1 := integral_ballPoissonKernel hR hp
  calc
    ‖ballPoissonIntegral R f p‖ ≤ ∫ z, ‖K z * f (ξ z)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, K z * M ∂μ := by
      apply integral_mono hKfi.norm (hKi.mul_const M)
      intro z
      change ‖K z * f (ξ z)‖ ≤ K z * M
      rw [norm_mul, Real.norm_of_nonneg (hK z)]
      exact mul_le_mul_of_nonneg_left (hM (ξ z) (mem_sphere_zero_iff_norm.2 (hξ z))) (hK z)
    _ = M := by rw [integral_mul_const, hKMass, one_mul]

/-- Brownian harmonic measure in a three-dimensional ball integrates continuous boundary data
against its Poisson kernel in normalized surface measure. -/
theorem integral_harmonicMeasure_ball_eq_ballPoissonIntegral
    {R : ℝ} (hR : 0 < R) {p : Ambient 3} (hp : p ∈ ball 0 R)
    {f : Ambient 3 → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂harmonicMeasure (ball 0 R) p) = ballPoissonIntegral R f p := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Ambient 3) R).exists_bound_of_continuousOn hf.continuousOn
  symm
  apply eq_integral_harmonicMeasure_of_smaller_ball_means hp
    (measurable_ballPoissonIntegral hf.measurable R) hf.measurable
    (fun _ hx ↦ norm_ballPoissonIntegral_le hR hx hf hM)
  · intro ξ hξ
    exact tendsto_ballPoissonIntegral_boundary hR f hf hξ
  · intro r hr hrR hp'
    exact (integral_harmonicMeasure_ballPoissonIntegral hr hrR hp' hf).symm


/-- The ordinary Brownian exit law is the Poisson-kernel density on the sphere. -/
theorem harmonicMeasure_ball_eq_map_withDensity_ballPoissonKernel
    {R : ℝ} (hR : 0 < R) {p : Ambient 3} (hp : p ∈ ball 0 R) :
    harmonicMeasure (ball 0 R) p =
      ((unitSphereProbability 3).withDensity (fun z : UnitSphere 3 =>
        ENNReal.ofReal (ballPoissonKernel R p (R • (z : Ambient 3))))).map
        (fun z : UnitSphere 3 => R • (z : Ambient 3)) := by
  let μ := unitSphereProbability 3
  let ξ (z : UnitSphere 3) : Ambient 3 := R • (z : Ambient 3)
  let K (z : UnitSphere 3) := ballPoissonKernel R p (ξ z)
  have hScale : Continuous ξ := continuous_subtype_val.const_smul R
  have hK (z : UnitSphere 3) : 0 ≤ K z := ballPoissonKernel_nonneg hp _
  have hKc : Continuous K := continuous_ballPoissonKernel_scale hR hp
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hKi : Integrable K μ :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKMass : ∫ z, K z ∂μ = 1 := integral_ballPoissonKernel hR hp
  let ν := μ.withDensity (fun z => ENNReal.ofReal (K z))
  let : IsProbabilityMeasure ν := ⟨by
    rw [show ν = μ.withDensity (fun z => ENNReal.ofReal (K z)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hK), hKMass,
      ENNReal.ofReal_one]⟩
  let : IsProbabilityMeasure (harmonicMeasure (ball 0 R) p) :=
    harmonicMeasure_isProbabilityMeasure (by decide : 0 < 3) _ isOpen_ball isBounded_ball
  change harmonicMeasure (ball 0 R) p = ν.map ξ
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_harmonicMeasure_ball_eq_ballPoissonIntegral hR hp f.continuous,
    integral_map hScale.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul hKc.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change K z * f (ξ z) = (ENNReal.ofReal (K z)).toReal • f (ξ z)
  rw [ENNReal.toReal_ofReal (hK z), smul_eq_mul]



/-- Iterated derivatives of a compactly parametrized smooth integrand pass through a weighted integral. -/
private theorem iteratedFDeriv_integral_mul_of_contDiffOn
    {X H E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {x₀ : H} {ε : ℝ} (hε : 0 < ε)
    {ξ : X → E} (hξ : Continuous ξ) {w : X → ℝ} (hw : Continuous w)
    {F : H × E → ℝ} {U : Set (H × E)} (hU : IsOpen U)
    {k : ℕ} (hF : ContDiffOn ℝ k F U)
    (hIn : ∀ x ∈ closedBall x₀ ε, ∀ z, (x, ξ z) ∈ U) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ z, F (x, ξ z) * w z ∂μ) x₀ =
      ∫ z, w z • iteratedFDeriv ℝ k (fun x ↦ F (x, ξ z)) x₀ ∂μ := by
  let s := ball x₀ ε
  let S : Set (H × X) := closedBall x₀ ε ×ˢ univ
  let D := ftaylorSeriesWithin ℝ F U
  let L : H →L[ℝ] H × E := ContinuousLinearMap.inl ℝ H E
  let P₀ (x : H) (z : X) (i : ℕ) :=
    (D (x, ξ z) i).compContinuousLinearMap (fun _ ↦ L)
  let P (x : H) (z : X) (i : ℕ) := w z • P₀ x z i
  have hs : IsOpen s := isOpen_ball
  have hx₀ : x₀ ∈ s := mem_ball_self hε
  have hTaylor := hF.ftaylorSeriesWithin hU.uniqueDiffOn
  have hSection (z : X) :
      HasFTaylorSeriesUpToOn k (fun x ↦ F (x, ξ z)) (P₀ · z) s := by
    let A : H →ᴬ[ℝ] H × E :=
      { toFun := fun x ↦ (x, ξ z)
        linear := LinearMap.inl ℝ H E
        map_vadd' p v := by simp
        cont := by fun_prop }
    exact (hTaylor.comp_continuousAffineMap A).mono
      (fun _ hx ↦ hIn _ (ball_subset_closedBall hx) z)
  have hWeighted (z : X) :
      HasFTaylorSeriesUpToOn k (fun x ↦ F (x, ξ z) * w z) (P · z) s := by
    let A : ℝ →L[ℝ] ℝ := w z • ContinuousLinearMap.id ℝ ℝ
    have hMul : (fun x ↦ F (x, ξ z) * w z) = A ∘ (fun x ↦ F (x, ξ z)) := by
      funext x
      change F (x, ξ z) * w z = w z * F (x, ξ z)
      exact mul_comm _ _
    have hScale : (P · z) = fun x i ↦ A.compContinuousMultilinearMap (P₀ x z i) := by
      funext x i
      ext v
      rfl
    rw [hMul, hScale]
    exact (hSection z).continuousLinearMap_comp A
  have hQ : Continuous (fun q : H × X ↦ (q.1, ξ q.2)) :=
    continuous_fst.prodMk (hξ.comp continuous_snd)
  have hPcont (i : ℕ) (hi : (i : ℕ∞ω) ≤ k) :
      ContinuousOn (fun q : H × X ↦ P q.1 q.2 i) S := by
    have hD : ContinuousOn (fun q : H × X ↦ D (q.1, ξ q.2) i) S :=
      (hTaylor.cont i hi).comp hQ.continuousOn (fun q hq ↦ hIn q.1 hq.1 q.2)
    have hP₀ : ContinuousOn (fun q : H × X ↦ P₀ q.1 q.2 i) S :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i ↦ L)).continuous.comp_continuousOn hD
    exact (hw.comp continuous_snd).continuousOn.smul hP₀
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_univ
  have hExist (i : ℕ) : ∃ B : ℝ, (i : ℕ∞ω) ≤ k → ∀ z : X, ∀ x ∈ s, ‖P x z i‖ ≤ B := by
    by_cases hi : (i : ℕ∞ω) ≤ k
    · obtain ⟨B, hB⟩ := (hS.image_of_continuousOn (hPcont i hi)).isBounded.exists_norm_le
      exact ⟨B, fun _ z x hx ↦ hB _ ⟨(x, z), ⟨ball_subset_closedBall hx, mem_univ z⟩, rfl⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose B hB using hExist
  have hInt : HasFTaylorSeriesUpToOn k (fun x ↦ ∫ z, F (x, ξ z) * w z ∂μ)
      (fun x i ↦ ∫ z, P x z i ∂μ) s := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound hs (bound := fun i _ ↦ B i)
    · intro x hx i hi
      have hC : Continuous (fun z ↦ P x z i) :=
        (hPcont i hi).comp_continuous (continuous_const.prodMk continuous_id)
          (fun z ↦ ⟨ball_subset_closedBall hx, mem_univ z⟩)
      exact hC.aestronglyMeasurable
    · exact Eventually.of_forall fun z x hx i hi ↦ hB i hi z x hx
    · exact fun i _ ↦ integrable_const (B i)
    · exact Eventually.of_forall hWeighted
  have hEq := hInt.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl hs.uniqueDiffOn hx₀
  rw [iteratedFDerivWithin_of_isOpen k hs hx₀] at hEq
  rw [← hEq]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    have hz := (hSection z).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k)
      le_rfl hs.uniqueDiffOn hx₀
    rw [iteratedFDerivWithin_of_isOpen k hs hx₀] at hz
    change w z • P₀ x₀ z k = _
    rw [hz]


/-- The center derivative of the unit-ball Poisson integral is the integral of the
corresponding kernel derivative against its continuous boundary data. -/
theorem iteratedFDeriv_ballPoissonIntegral_one_zero (k : ℕ)
    {f : Ambient 3 → ℝ} (hf : Continuous f) :
    iteratedFDeriv ℝ k (ballPoissonIntegral 1 f) 0 =
      ∫ z : UnitSphere 3, f (z : Ambient 3) •
        iteratedFDeriv ℝ k (fun x ↦ ballPoissonKernel 1 x (z : Ambient 3)) 0
          ∂unitSphereProbability 3 := by
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let : IsProbabilityMeasure (unitSphereProbability 3) := unitSphereProbability_three
  let U : Set (Ambient 3 × Ambient 3) := {q | q.1 ≠ q.2}
  let F : Ambient 3 × Ambient 3 → ℝ := fun q ↦ ballPoissonKernel 1 q.1 q.2
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_snd
  have hF : ContDiffOn ℝ k F U := by
    intro q hq
    have hDen : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hq
    have hDist : ContDiffAt ℝ k (fun v : Ambient 3 × Ambient 3 ↦ ‖v.1 - v.2‖) q :=
      (contDiff_fst.sub contDiff_snd).contDiffAt.norm ℝ hDen
    have hFirst : ContDiffAt ℝ k (fun v : Ambient 3 × Ambient 3 ↦ ‖v.1‖ ^ 2) q :=
      contDiff_fst.contDiffAt.norm_sq ℝ
    exact ((contDiffAt_const.sub (hFirst.div_const _)).mul
      ((contDiffAt_const.div hDist (norm_ne_zero_iff.mpr hDen)).pow 3)).contDiffWithinAt
  have hIn (x : Ambient 3) (hx : x ∈ closedBall (0 : Ambient 3) (1 / 2)) (z : UnitSphere 3) :
      (x, (z : Ambient 3)) ∈ U := by
    have hx' : ‖x‖ ≤ (1 / 2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hz : ‖(z : Ambient 3)‖ = 1 := mem_sphere_zero_iff_norm.1 z.property
    change x ≠ (z : Ambient 3)
    intro h
    rw [h, hz] at hx'
    norm_num at hx'
  unfold ballPoissonIntegral
  simp only [one_smul]
  have h := iteratedFDeriv_integral_mul_of_contDiffOn
    (μ := unitSphereProbability 3) (F := F) (ξ := fun z : UnitSphere 3 ↦ (z : Ambient 3))
    (w := fun z : UnitSphere 3 ↦ f (z : Ambient 3))
    (x₀ := (0 : Ambient 3)) (by norm_num : 0 < (1 / 2 : ℝ))
    continuous_subtype_val (hf.comp continuous_subtype_val) hU hF hIn
  exact h

/-- An order-`k` pointwise kernel tensor bound transfers to the Poisson integral with a
factor equal to the uniform boundary bound. -/
theorem norm_iteratedFDeriv_ballPoissonIntegral_one_zero_le (k : ℕ)
    {f : Ambient 3 → ℝ} (hf : Continuous f) {B M : ℝ}
    (hB : ∀ z : UnitSphere 3,
      ‖iteratedFDeriv ℝ k (fun x ↦ ballPoissonKernel 1 x (z : Ambient 3)) 0‖ ≤ B)
    (hM : ∀ z : UnitSphere 3, ‖f (z : Ambient 3)‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (ballPoissonIntegral 1 f) 0‖ ≤ B * M := by
  let : IsProbabilityMeasure (unitSphereProbability 3) := unitSphereProbability_three
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure (unitSphereProbability 3)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM z)
  rw [iteratedFDeriv_ballPoissonIntegral_one_zero k hf]
  have h := norm_integral_le_of_norm_le_const (μ := unitSphereProbability 3)
    (C := B * M) (f := fun z : UnitSphere 3 ↦ f (z : Ambient 3) •
      iteratedFDeriv ℝ k (fun x ↦ ballPoissonKernel 1 x (z : Ambient 3)) 0)
    (Eventually.of_forall fun z ↦ by
      rw [norm_smul, mul_comm B M]
      exact mul_le_mul (hM z) (hB z) (norm_nonneg _) hM₀)
  simpa [measureReal_def] using h

end

end Harmonic.BallPoisson
