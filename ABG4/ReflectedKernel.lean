module

public import Harmonic.BallPoisson
public import Harmonic.ExitPotential
import Harmonic.CoordinateSymmetry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-!
# The normal derivative of the reflected ball Poisson kernel
-/

open Filter Harmonic Harmonic.BallPoisson InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian Pointwise Topology

@[expose] public section

namespace ABG4.ReflectedKernel

private theorem hasDerivAt_normalized_sq (D b R : ℝ) :
    HasDerivAt (fun z : ℝ => (D + z ^ 2 + 2 * z * b) / R ^ 2)
      (2 * b / R ^ 2) 0 := by
  have hz := hasDerivAt_id (0 : ℝ)
  simpa using (((hz.pow 2).const_add D).add ((hz.const_mul 2).mul_const b)).div_const (R ^ 2)

/-- At the plate, the two inverse-cube factors have equal values and opposite derivatives. -/
private theorem hasDerivAt_oddPoissonScalar {A D b R : ℝ} (hD : 0 < D) (hR : 0 < R) :
    HasDerivAt
      (fun z : ℝ =>
        (1 - (A + z ^ 2) / R ^ 2) *
          (((D + z ^ 2 - 2 * z * b) / R ^ 2) ^ (-(3 : ℝ) / 2) -
            ((D + z ^ 2 + 2 * z * b) / R ^ 2) ^ (-(3 : ℝ) / 2)))
      (6 * b / R ^ 2 * ((1 - A / R ^ 2) * (D / R ^ 2) ^ (-(5 : ℝ) / 2))) 0 := by
  have hDp : D / R ^ 2 ≠ 0 := by positivity
  have hplus := hasDerivAt_normalized_sq D b R
  have hminus : HasDerivAt (fun z : ℝ => (D + z^2 - 2*z*b) / R^2)
      (-(2 * b) / R^2) 0 := by
    convert hasDerivAt_normalized_sq D (-b) R using 1
    · ext z
      ring_nf
    · ring_nf
  have hpowplus := hplus.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by simpa using hDp))
  have hpowminus := hminus.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by simpa using hDp))
  have hfactor : HasDerivAt (fun z : ℝ => 1 - (A + z^2) / R^2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add A).div_const (R ^ 2) |>.const_sub 1
  convert hfactor.mul (hpowminus.sub hpowplus) using 1
  simp only [add_zero, mul_zero, zero_mul, sub_zero, zero_add]
  rw [show (-(3 : ℝ) / 2 - 1) = -(5 : ℝ) / 2 by norm_num]
  ring_nf

private theorem div_pow_three_eq_rpow {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    (R / s) ^ 3 = (s ^ 2 / R ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hq : 0 ≤ s / R := div_nonneg hs hR.le
  rw [← div_pow, ← Real.rpow_natCast (s / R) 2, ← Real.rpow_mul hq]
  rw [show (↑(2 : ℕ) * (-(3 : ℝ) / 2)) = -(3 : ℝ) by norm_num, Real.rpow_neg hq,
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast, ← inv_pow, inv_div]

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection of a pole through the plane orthogonal to the unit normal. -/
def reflectPole (n ξ : E) : E :=
  ξ - (2 * ⟪ξ, n⟫_ℝ) • n

private theorem norm_add_normal_sq {n : E} (hn : ‖n‖ = 1) (x : E) (z : ℝ) :
    ‖x + z • n‖ ^ 2 = ‖x‖ ^ 2 + 2 * z * ⟪x, n⟫_ℝ + z ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  ring_nf

private theorem norm_sub_pole_normal_sq {x n ξ : E} (hn : ‖n‖ = 1) (hx : ⟪x, n⟫_ℝ = 0) (z : ℝ) :
    ‖x + z • n - ξ‖ ^ 2 = ‖x - ξ‖ ^ 2 + z ^ 2 - 2 * z * ⟪ξ, n⟫_ℝ := by
  rw [show x + z • n - ξ = (x - ξ) + z • n by abel, norm_add_normal_sq hn, inner_sub_left, hx]
  ring_nf

private theorem norm_sub_reflectPole_normal_sq {x n ξ : E} (hn : ‖n‖ = 1) (hx : ⟪x, n⟫_ℝ = 0) (z : ℝ) :
    ‖x + z • n - reflectPole n ξ‖ ^ 2 = ‖x - ξ‖ ^ 2 + z ^ 2 + 2 * z * ⟪ξ, n⟫_ℝ := by
  rw [show x + z • n - reflectPole n ξ = (x - ξ) + (z + 2 * ⟪ξ, n⟫_ℝ) • n by
    unfold reflectPole
    rw [add_smul]
    abel]
  rw [norm_add_normal_sq hn, inner_sub_left, hx]
  ring_nf

/-- The plate-normal derivative of the difference of the direct and reflected Poisson kernels.
The scalar coefficients are those of the three-dimensional ball. -/
private theorem hasDerivAt_oddBallPoissonNormal {x n ξ : E} {R : ℝ}
    (hR : 0 < R) (hn : ‖n‖ = 1) (hx : ⟪x, n⟫_ℝ = 0) (hpole : x ≠ ξ) :
    HasDerivAt (fun z : ℝ =>
      (1 - ‖x + z • n‖ ^ 2 / R ^ 2) * (R / ‖x + z • n - ξ‖) ^ 3 -
      (1 - ‖x + z • n‖ ^ 2 / R ^ 2) * (R / ‖x + z • n - reflectPole n ξ‖) ^ 3)
      (6 * ⟪ξ, n⟫_ℝ / R ^ 2 *
        ((1 - ‖x‖ ^ 2 / R ^ 2) * (‖x - ξ‖ ^ 2 / R ^ 2) ^ (-(5 : ℝ) / 2))) 0 := by
  have hD : 0 < ‖x - ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpole)) 2
  convert hasDerivAt_oddPoissonScalar (A := ‖x‖ ^ 2) (b := ⟪ξ, n⟫_ℝ) hD hR using 1
  ext z
  rw [div_pow_three_eq_rpow hR (norm_nonneg (x + z • n - ξ)),
    div_pow_three_eq_rpow hR (norm_nonneg (x + z • n - reflectPole n ξ)),
    norm_sub_pole_normal_sq hn hx, norm_sub_reflectPole_normal_sq hn hx,
    norm_add_normal_sq hn, hx, mul_zero, add_zero, mul_sub]

/-- The normalized horizontal projection of a pole has norm at most one. -/
theorem norm_normalizedTangentialPole_le_one {n ξ : E} {R : ℝ}
    (hR : 0 < R) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = R) :
    ‖R⁻¹ • (ξ - ⟪ξ, n⟫_ℝ • n)‖ ≤ 1 := by
  have hsq : ‖ξ - ⟪ξ, n⟫_ℝ • n‖ ^ 2 = R ^ 2 - ⟪ξ, n⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
      sq_abs, hξ]
    ring_nf
  have hnorm : ‖ξ - ⟪ξ, n⟫_ℝ • n‖ ≤ R := by
    nlinarith [norm_nonneg (ξ - ⟪ξ, n⟫_ℝ • n), sq_nonneg ⟪ξ, n⟫_ℝ]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
  exact (div_le_one hR).2 hnorm

/-- The dot-product form of the squared distance on the plate, in unit ball coordinates. -/
theorem normalizedPlateDistance_eq {x n ξ : E} {R : ℝ}
    (hR : 0 < R) (hx : ⟪x, n⟫_ℝ = 0) (hξ : ‖ξ‖ = R) :
    ‖x - ξ‖ ^ 2 / R ^ 2 =
      1 + ‖R⁻¹ • x‖ ^ 2 -
        2 * ⟪R⁻¹ • x, R⁻¹ • (ξ - ⟪ξ, n⟫_ℝ • n)⟫_ℝ := by
  rw [norm_sub_sq_real, hξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hx]
  field_simp
  ring_nf

/-- The plate kernel in unit ball coordinates, as a function of the horizontal pole. -/
noncomputable def platePoissonNormalKernel (Y v : E) : ℝ :=
  (1 - ‖Y‖ ^ 2) * (1 + ‖Y‖ ^ 2 - 2 * ⟪Y, v⟫_ℝ) ^ (-(5 : ℝ) / 2)

/-- The plate-normal derivative of the direct-minus-reflected kernel in the paper's unit-ball coordinates. -/
theorem hasDerivAt_oddBallPoissonNormal_eq_plateKernel {x n ξ : Ambient 3} {R : ℝ}
    (hR : 0 < R) (hn : ‖n‖ = 1) (hx : ⟪x, n⟫_ℝ = 0) (hξ : ‖ξ‖ = R)
    (hinside : ‖x‖ < R) :
    HasDerivAt (fun z : ℝ =>
      ballPoissonKernel R (x + z • n) ξ - ballPoissonKernel R (x + z • n) (reflectPole n ξ))
      (6 * ⟪ξ, n⟫_ℝ / R ^ 2 *
        platePoissonNormalKernel (R⁻¹ • x) (R⁻¹ • (ξ - ⟪ξ, n⟫_ℝ • n))) 0 := by
  have hpole : x ≠ ξ := by
    intro h
    exact (ne_of_lt hinside) (h ▸ hξ)
  have hnorm : ‖R⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul, div_pow]
  rw [platePoissonNormalKernel, ← normalizedPlateDistance_eq hR hx hξ, hnorm]
  exact hasDerivAt_oddBallPoissonNormal hR hn hx hpole

@[simp] theorem platePoissonNormalKernel_zero (v : E) :
    platePoissonNormalKernel 0 v = 1 := by
  simp [platePoissonNormalKernel]

private theorem square_rpow_neg_five_half {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ (-(5 : ℝ) / 2) = (a ^ 5)⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  rw [show (↑(2 : ℕ) * (-(5 : ℝ) / 2)) = -(5 : ℝ) by norm_num, Real.rpow_neg ha,
    show (5 : ℝ) = ↑(5 : ℕ) by norm_num, Real.rpow_natCast]

/-- Radial two-sided bounds for each normalized plate kernel. -/
theorem platePoissonNormalKernel_bounds {Y v : E} {r : ℝ}
    (hY : ‖Y‖ ≤ r) (hr : r < 1) (hv : ‖v‖ ≤ 1) :
    (1 - r) / (1 + r) ^ 4 ≤ platePoissonNormalKernel Y v ∧
      platePoissonNormalKernel Y v ≤ (1 + r) / (1 - r) ^ 4 := by
  let t := ‖Y‖
  let d := 1 + t ^ 2 - 2 * ⟪Y, v⟫_ℝ
  have ht : 0 ≤ t := norm_nonneg _
  have htr : t ≤ r := hY
  have ht1 : t < 1 := htr.trans_lt hr
  have hr0 : 0 ≤ r := ht.trans htr
  have hm : 0 < 1 - t := sub_pos.mpr ht1
  have hp : 0 < 1 + t := by positivity
  have hf : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_pos hm hp]
  have hi : |⟪Y, v⟫_ℝ| ≤ t := by
    calc
      _ ≤ t * ‖v‖ := abs_real_inner_le_norm Y v
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hv ht
      _ = t := mul_one t
  have hdlo : (1 - t) ^ 2 ≤ d := by dsimp [d]; linarith [le_of_abs_le hi]
  have hdhi : d ≤ (1 + t) ^ 2 := by dsimp [d]; linarith [neg_le_of_abs_le hi]
  have hd : 0 < d := (pow_pos hm 2).trans_le hdlo
  have hlo := Real.rpow_le_rpow_of_nonpos hd hdhi (by norm_num : -(5 : ℝ) / 2 ≤ 0)
  have hhi := Real.rpow_le_rpow_of_nonpos (pow_pos hm 2) hdlo
    (by norm_num : -(5 : ℝ) / 2 ≤ 0)
  rw [square_rpow_neg_five_half hp.le] at hlo
  rw [square_rpow_neg_five_half hm.le] at hhi
  have heqp : (1 - t) / (1 + t) ^ 4 = (1 - t ^ 2) * ((1 + t) ^ 5)⁻¹ := by
    field_simp
    ring_nf
  have heqm : (1 - t ^ 2) * ((1 - t) ^ 5)⁻¹ = (1 + t) / (1 - t) ^ 4 := by
    field_simp
    ring_nf
  change _ ≤ (1 - t ^ 2) * d ^ (-(5 : ℝ) / 2) ∧
    (1 - t ^ 2) * d ^ (-(5 : ℝ) / 2) ≤ _
  constructor
  · calc
      (1 - r) / (1 + r) ^ 4 ≤ (1 - t) / (1 + t) ^ 4 := by gcongr
      _ = (1 - t ^ 2) * ((1 + t) ^ 5)⁻¹ := heqp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hf
  · calc
      _ ≤ (1 - t ^ 2) * ((1 - t) ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hhi hf
      _ = (1 + t) / (1 - t) ^ 4 := heqm
      _ ≤ (1 + r) / (1 - r) ^ 4 := by gcongr

theorem platePoissonNormalKernel_le_128 {Y v : E} (hY : ‖Y‖ ≤ 47 / 74)
    (hv : ‖v‖ ≤ 1) : platePoissonNormalKernel Y v ≤ 128 := by
  calc
    _ ≤ (1 + (47 / 74 : ℝ)) / (1 - 47 / 74) ^ 4 :=
      (platePoissonNormalKernel_bounds hY (by norm_num) hv).2
    _ ≤ _ := by norm_num

theorem one_div_sixteen_le_platePoissonNormalKernel {Y v : E}
    (hY : ‖Y‖ ≤ 71 / 148) (hv : ‖v‖ ≤ 1) :
    1 / 16 ≤ platePoissonNormalKernel Y v := by
  calc
    _ ≤ (1 - (71 / 148 : ℝ)) / (1 + 71 / 148) ^ 4 := by norm_num
    _ ≤ _ := (platePoissonNormalKernel_bounds hY (by norm_num) hv).1

private theorem convexOn_inverse_five_half :
    ConvexOn ℝ (Set.Ioi 0) (fun a : ℝ => a ^ (-(5 : ℝ) / 2)) := by
  have hderiv (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun b : ℝ => b ^ (-(5 : ℝ) / 2))
        (-(5 : ℝ) / 2 * a ^ (-(5 : ℝ) / 2 - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · intro a ha
    exact (hderiv a ha).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro a ha
    exact (hderiv a ha).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro a ha b hb hab
    rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num))
      (by norm_num)

private theorem inverse_five_half_lower {s : ℝ} (hs : 0 ≤ s) :
    1 - (5 / 2 : ℝ) * s ≤ (1 + s) ^ (-(5 : ℝ) / 2) := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have hd : HasDerivAt (fun a : ℝ => a ^ (-(5 : ℝ) / 2)) (-(5 : ℝ) / 2) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := -(5 : ℝ) / 2) (Or.inl one_ne_zero)
  have hsecant := convexOn_inverse_five_half.le_slope_of_hasDerivAt
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 + s : ℝ) ∈ Set.Ioi 0 by exact add_pos_of_pos_of_nonneg one_pos hs)
    (lt_add_of_pos_right 1 h) hd
  rw [slope_def_field, Real.one_rpow, add_sub_cancel_left] at hsecant
  linarith [(le_div_iff₀ h).mp hsecant]

/-- The antipodal plate average has the quadratic lower bound used for the old core mass. -/
theorem platePoissonNormalKernel_add_antipodal_lower {Y v : E}
    (hY : ‖Y‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 - (7 / 2 : ℝ) * ‖Y‖ ^ 2 ≤
      (platePoissonNormalKernel Y v + platePoissonNormalKernel (-Y) v) / 2 := by
  let t := ‖Y‖
  let s := t ^ 2
  let a := 1 + s - 2 * ⟪Y, v⟫_ℝ
  let b := 1 + s + 2 * ⟪Y, v⟫_ℝ
  have ht : 0 ≤ t := norm_nonneg _
  have hs : 0 ≤ s := sq_nonneg t
  have hs1 : 0 ≤ 1 - s := by
    dsimp [s]
    nlinarith [mul_nonneg (show 0 ≤ 1 - t from sub_nonneg.mpr hY.le) (show 0 ≤ 1 + t by positivity)]
  have hi : |⟪Y, v⟫_ℝ| ≤ t := by
    calc
      _ ≤ t * ‖v‖ := abs_real_inner_le_norm Y v
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hv ht
      _ = t := mul_one t
  have hpos : 0 < (1 - t) ^ 2 := pow_pos (sub_pos.mpr hY) 2
  have ha : 0 < a := hpos.trans_le (by dsimp [a, s]; linarith [le_of_abs_le hi])
  have hb : 0 < b := hpos.trans_le (by dsimp [b, s]; linarith [neg_le_of_abs_le hi])
  have hmid := convexOn_inverse_five_half.2
    (show a ∈ Set.Ioi 0 from ha) (show b ∈ Set.Ioi 0 from hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hab : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = 1 + s := by dsimp [a, b]; ring
  rw [hab] at hmid
  have hpair : platePoissonNormalKernel Y v + platePoissonNormalKernel (-Y) v =
      (1 - s) * (a ^ (-(5 : ℝ) / 2) + b ^ (-(5 : ℝ) / 2)) := by
    unfold platePoissonNormalKernel
    rw [norm_neg, inner_neg_left, ← mul_add]
    dsimp [a, b, s, t]
    ring_nf
  change 1 - (7 / 2 : ℝ) * s ≤ _
  rw [hpair]
  calc
    1 - (7 / 2 : ℝ) * s ≤ (1 - s) * (1 - (5 / 2 : ℝ) * s) := by
      nlinarith [sq_nonneg s]
    _ ≤ (1 - s) * (1 + s) ^ (-(5 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (inverse_five_half_lower hs) hs1
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hmid hs1 using 1
      ring_nf


end Geometry

noncomputable section

/-- A Euclidean linear isometry acts on the unit sphere. -/
def sphereIsometry {d : ℕ} (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    UnitSphere d ≃ᵢ UnitSphere d where
  toEquiv :=
    { toFun := fun u => ⟨L u, mem_sphere_zero_iff_norm.2
        (by rw [L.norm_map, mem_sphere_zero_iff_norm.1 u.2])⟩
      invFun := fun u => ⟨L.symm u, mem_sphere_zero_iff_norm.2
        (by rw [L.symm.norm_map, mem_sphere_zero_iff_norm.1 u.2])⟩
      left_inv := fun u => Subtype.ext (L.symm_apply_apply u)
      right_inv := fun u => Subtype.ext (L.apply_symm_apply u) }
  isometry_toFun := Isometry.of_dist_eq fun u v => L.isometry.dist_eq u v

@[simp] theorem coe_sphereIsometry {d : ℕ} (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (u : UnitSphere d) :
    (sphereIsometry L u : Ambient d) = L u := rfl

/-- The normalized polar surface measure is invariant under linear isometries. -/
theorem measurePreserving_sphereIsometry {d : ℕ} (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    MeasurePreserving (sphereIsometry L) (unitSphereProbability d) (unitSphereProbability d) := by
  let e := sphereIsometry L
  have he : Measurable e := e.toHomeomorph.measurable
  refine ⟨he, ?_⟩
  ext S hS
  rw [Measure.map_apply he hS]
  let cone (T : Set (UnitSphere d)) := Ioo (0 : ℝ) 1 • (Subtype.val '' T : Set (Ambient d))
  have hcone : cone (e ⁻¹' S) = L ⁻¹' cone S := by
    ext x
    change (x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' (e ⁻¹' S) : Set (Ambient d))) ↔
      (L x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' S : Set (Ambient d)))
    constructor
    · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨a, ha, _, ⟨e u, hu, rfl⟩, (L.map_smul a _).symm⟩
    · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, hax⟩
      refine ⟨a, ha, _, ⟨e.symm u, ?_, rfl⟩, ?_⟩
      · change e (e.symm u) ∈ S
        simpa using hu
      · apply L.injective
        rw [L.map_smul]
        have h := congrArg (fun v : UnitSphere d => (v : Ambient d)) (e.apply_symm_apply u)
        change L (e.symm u : Ambient d) = (u : Ambient d) at h
        rw [h]
        exact hax
  have hvol : (volume : Measure (Ambient d)) (cone (e ⁻¹' S)) = volume (cone S) := by
    rw [hcone, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]
  simp only [unitSphereProbability, smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ (he hS), Measure.toSphere_apply' _ hS]
  exact congrArg (fun a : ℝ≥0∞ => ((volume : Measure (Ambient d)).toSphere univ)⁻¹ *
    ((Module.finrank ℝ (Ambient d) : ℝ≥0∞) * a)) hvol

/-- Ambient reflection in the plane orthogonal to the specified normal. -/
def plateReflection {d : ℕ} (n : Ambient d) : Ambient d ≃ₗᵢ[ℝ] Ambient d :=
  (ℝ ∙ n)ᗮ.reflection

theorem plateReflection_apply {d : ℕ} {n : Ambient d} (hn : ‖n‖ = 1) (u : Ambient d) :
    plateReflection n u = u - (2 * ⟪u, n⟫_ℝ) • n := by
  rw [plateReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    hn]
  norm_num [real_inner_comm n u, two_smul, two_mul, add_smul]

theorem plateReflection_eq_reflectPole {d : ℕ} {n : Ambient d} (hn : ‖n‖ = 1)
    (x : Ambient d) : plateReflection n x = reflectPole n x := plateReflection_apply hn x

@[simp] theorem plateReflection_plateReflection {d : ℕ} (n u : Ambient d) :
    plateReflection n (plateReflection n u) = u :=
  Submodule.reflection_reflection _ u

/-- The reflection in a plate acts on sphere points and preserves surface measure. -/
def spherePlateReflection {d : ℕ} (n : Ambient d) : UnitSphere d ≃ᵢ UnitSphere d :=
  sphereIsometry (plateReflection n)

@[simp] theorem coe_spherePlateReflection {d : ℕ} (n : Ambient d) (u : UnitSphere d) :
    (spherePlateReflection n u : Ambient d) = plateReflection n u := rfl

@[simp] theorem spherePlateReflection_spherePlateReflection {d : ℕ} (n : Ambient d)
    (u : UnitSphere d) : spherePlateReflection n (spherePlateReflection n u) = u := by
  apply Subtype.ext
  simp

theorem measurePreserving_spherePlateReflection {d : ℕ} (n : Ambient d) :
    MeasurePreserving (spherePlateReflection n)
      (unitSphereProbability d) (unitSphereProbability d) :=
  measurePreserving_sphereIsometry _

theorem inner_spherePlateReflection {d : ℕ} {n : Ambient d} (hn : ‖n‖ = 1)
    (u : UnitSphere d) :
    ⟪(spherePlateReflection n u : Ambient d), n⟫_ℝ = -⟪(u : Ambient d), n⟫_ℝ := by
  rw [coe_spherePlateReflection, plateReflection_apply hn, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn]
  ring

/-- The open hemisphere towards the specified normal. -/
def upperHemisphere {d : ℕ} (n : Ambient d) : Set (UnitSphere d) :=
  {u | 0 < ⟪(u : Ambient d), n⟫_ℝ}

theorem measurableSet_upperHemisphere {d : ℕ} (n : Ambient d) :
    MeasurableSet (upperHemisphere n) :=
  (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet

/-- Pair the two halves of a sphere integral when the integrand vanishes on the equator. -/
theorem integral_eq_upperHemisphere_add_reflection {d : ℕ} {n : Ambient d}
    (hn : ‖n‖ = 1) {F : UnitSphere d → ℝ}
    (hF : Integrable F (unitSphereProbability d))
    (hequator : ∀ u : UnitSphere d, ⟪(u : Ambient d), n⟫_ℝ = 0 → F u = 0) :
    (∫ u, F u ∂unitSphereProbability d) =
      ∫ u in upperHemisphere n, (F u + F (spherePlateReflection n u)) ∂unitSphereProbability d := by
  let μ := unitSphereProbability d
  let ρ := spherePlateReflection n
  let U := upperHemisphere n
  have hU : MeasurableSet U := measurableSet_upperHemisphere n
  have hpreserve : MeasurePreserving ρ μ μ := measurePreserving_spherePlateReflection n
  have hFρ : Integrable (fun u => F (ρ u)) μ := hpreserve.integrable_comp_of_integrable hF
  have hI : Integrable (U.indicator F) μ := hF.indicator hU
  have hIρ : Integrable (U.indicator (fun u => F (ρ u))) μ := hFρ.indicator hU
  have hsplit (u : UnitSphere d) :
      F u = U.indicator F u + U.indicator (fun v => F (ρ v)) (ρ u) := by
    have htwice : ρ (ρ u) = u := spherePlateReflection_spherePlateReflection n u
    have hupper (v : UnitSphere d) : v ∈ U ↔ 0 < ⟪(v : Ambient d), n⟫_ℝ := Iff.rfl
    have hflip : ⟪(ρ u : Ambient d), n⟫_ℝ = -⟪(u : Ambient d), n⟫_ℝ :=
      inner_spherePlateReflection hn u
    rcases lt_trichotomy 0 ⟪(u : Ambient d), n⟫_ℝ with h | h | h
    · have hmem := (hupper u).2 h
      have hnot : ρ u ∉ U := by rw [hupper, hflip]; linarith
      simp [indicator_of_mem hmem, indicator_of_notMem hnot]
    · have hnot : u ∉ U := by rw [hupper, ← h]; simp
      have hnotρ : ρ u ∉ U := by rw [hupper, hflip, ← h]; simp
      simp [indicator_of_notMem hnot, indicator_of_notMem hnotρ, hequator u h.symm]
    · have hnot : u ∉ U := by rw [hupper]; linarith
      have hmem : ρ u ∈ U := by rw [hupper, hflip]; linarith
      simp [indicator_of_notMem hnot, indicator_of_mem hmem, htwice]
  change (∫ u, F u ∂μ) = ∫ u in U, (F u + F (ρ u)) ∂μ
  calc
    (∫ u, F u ∂μ) = ∫ u, (U.indicator F u + U.indicator (fun v => F (ρ v)) (ρ u)) ∂μ :=
      integral_congr_ae (ae_of_all _ hsplit)
    _ = (∫ u, U.indicator F u ∂μ) + ∫ u, U.indicator (fun v => F (ρ v)) (ρ u) ∂μ :=
      integral_add hI (hpreserve.integrable_comp_of_integrable hIρ)
    _ = (∫ u in U, F u ∂μ) + ∫ u in U, F (ρ u) ∂μ := by
      rw [hpreserve.integral_comp ρ.toHomeomorph.measurableEmbedding, integral_indicator hU,
        integral_indicator hU]
    _ = _ := (integral_add hF.integrableOn hFρ.integrableOn).symm

/-- Odd boundary data convert a sphere integral to the reflected-kernel difference. -/
theorem integral_mul_odd_eq_upperHemisphere {d : ℕ} {n : Ambient d} (hn : ‖n‖ = 1)
    {K f : UnitSphere d → ℝ}
    (hi : Integrable (fun u => K u * f u) (unitSphereProbability d))
    (hodd : ∀ u, f (spherePlateReflection n u) = -f u) :
    (∫ u, K u * f u ∂unitSphereProbability d) =
      ∫ u in upperHemisphere n,
        (K u - K (spherePlateReflection n u)) * f u ∂unitSphereProbability d := by
  have hequator (u : UnitSphere d) (hu : ⟪(u : Ambient d), n⟫_ℝ = 0) :
      K u * f u = 0 := by
    have hfixed : spherePlateReflection n u = u := by
      apply Subtype.ext
      simp [plateReflection_apply hn, hu]
    have hzero := hodd u
    rw [hfixed] at hzero
    rw [show f u = 0 by linarith, mul_zero]
  rw [integral_eq_upperHemisphere_add_reflection hn hi hequator]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp
  rw [hodd]
  ring

/-- The odd-data pairing for an ambient kernel evaluated on a radius-`R` sphere. -/
theorem integral_mul_odd_eq_upperHemisphere_scaled {d : ℕ} {n : Ambient d}
    (hn : ‖n‖ = 1) {R : ℝ} {K f : Ambient d → ℝ}
    (hi : Integrable (fun u : UnitSphere d => K (R • (u : Ambient d)) * f (R • (u : Ambient d)))
      (unitSphereProbability d))
    (hodd : ∀ x, f (plateReflection n x) = -f x) :
    (∫ u : UnitSphere d, K (R • (u : Ambient d)) * f (R • (u : Ambient d))
      ∂unitSphereProbability d) =
      ∫ u in upperHemisphere n,
        (K (R • (u : Ambient d)) - K (plateReflection n (R • (u : Ambient d)))) *
          f (R • (u : Ambient d)) ∂unitSphereProbability d := by
  let k (u : UnitSphere d) := K (R • (u : Ambient d))
  let g (u : UnitSphere d) := f (R • (u : Ambient d))
  have hg (u : UnitSphere d) : g (spherePlateReflection n u) = -g u := by
    dsimp only [g]
    rw [coe_spherePlateReflection, ← (plateReflection n).map_smul, hodd]
  simpa only [k, g, coe_spherePlateReflection, (plateReflection n).map_smul] using
    integral_mul_odd_eq_upperHemisphere hn (K := k) (f := g) hi hg


/-- The odd extension across the zero set of the normal functional. -/
def oddHalfBallData (e : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (normal : Ambient 3 →L[ℝ] ℝ) (u : Ambient 3 → ℝ) (x : Ambient 3) : ℝ :=
  if 0 ≤ normal x then u x else -u (e x)

theorem continuous_oddHalfBallData {e : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3}
    {normal : Ambient 3 →L[ℝ] ℝ} {u : Ambient 3 → ℝ}
    (he : ∀ x, normal x = 0 → e x = x) (hu : Continuous u)
    (hZero : ∀ x, normal x = 0 → u x = 0) : Continuous (oddHalfBallData e normal u) := by
  unfold oddHalfBallData
  apply hu.if _ (hu.comp e.continuous).neg
  intro x hx
  let P : Set (Ambient 3) := {y | 0 ≤ normal y}
  have hP : IsClosed P := isClosed_le continuous_const normal.continuous
  have hxge : 0 ≤ normal x := show x ∈ P from (hP.closure_eq ▸ hx.1)
  have hxle : normal x ≤ 0 := by
    by_contra! hpos
    have hQ : IsOpen {y : Ambient 3 | 0 < normal y} := isOpen_lt continuous_const normal.continuous
    have hQP : {y : Ambient 3 | 0 < normal y} ⊆ P := fun y hy ↦
      (show 0 < normal y from hy).le
    exact hx.2 ((hQ.subset_interior_iff.2 hQP) hpos)
  have hz := le_antisymm hxle hxge
  change u x = -u (e x)
  rw [he x hz, hZero x hz, neg_zero]

theorem oddHalfBallData_reflect {e : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3}
    {normal : Ambient 3 →L[ℝ] ℝ} {u : Ambient 3 → ℝ}
    (he : ∀ x, e (e x) = x) (hn : ∀ x, normal (e x) = -normal x)
    (hZero : ∀ x, normal x = 0 → u x = 0) (x : Ambient 3) :
    oddHalfBallData e normal u (e x) = -oddHalfBallData e normal u x := by
  unfold oddHalfBallData
  rw [hn x]
  rcases lt_trichotomy (normal x) 0 with h | h | h
  · simp [neg_nonneg.mpr h.le, not_le.mpr h]
  · simp [h, hZero x h, hZero (e x) (by rw [hn x, h, neg_zero])]
  · simp [not_le.mpr (neg_neg_of_pos h), h.le, he x]

/-- If reflected boundary data give zero full-ball exit expectation on the plane, their
full-ball exit expectation agrees with the original harmonic function on the upper half-ball. -/
private theorem integral_oddHalfBallData_eq_of_plane_zero {R : ℝ} (hR : 0 < R)
    {e : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3} {normal : Ambient 3 →L[ℝ] ℝ} {u : Ambient 3 → ℝ}
    (he : ∀ x, normal x = 0 → e x = x) (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, normal x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < normal x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < normal x}, (Δ u) x = 0)
    (hPlane : ∀ x ∈ ball 0 R, normal x = 0 →
      (∫ y, oddHalfBallData e normal u y ∂harmonicMeasure (ball 0 R) x) = 0)
    {p : Ambient 3} (hp : p ∈ ball 0 R ∩ {x | 0 < normal x}) :
    u p = ∫ y, oddHalfBallData e normal u y ∂harmonicMeasure (ball 0 R) p := by
  let V := ball (0 : Ambient 3) R
  let D := V ∩ {x | 0 < normal x}
  let f := oddHalfBallData e normal u
  have hV : IsOpen V := isOpen_ball
  have hVB : Bornology.IsBounded V := isBounded_ball
  have hD : IsOpen D := hV.inter (isOpen_lt continuous_const normal.continuous)
  have hDB : Bornology.IsBounded D := hVB.subset inter_subset_left
  have hDc : Dᶜ.Nonempty := ⟨0, by simp [D]⟩
  have hFd : Continuous f := continuous_oddHalfBallData he hu hZero
  have hUmean : u p = ∫ y, u y ∂harmonicMeasure D p :=
    integral_harmonicMeasure_eq_of_laplacian_zero_on (by decide : 0 < 3)
      hD hDc hD hDB Subset.rfl hp hu hu0 hC hLap
  have hProb : IsProbabilityMeasure (harmonicMeasure V p) :=
    harmonicMeasure_isProbabilityMeasure (by decide) p hV hVB
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Ambient 3) R).exists_bound_of_continuousOn hFd.continuousOn
  have hFint : Integrable f (harmonicMeasure V p) := by
    apply (integrable_const M).mono' hFd.measurable.aestronglyMeasurable
    filter_upwards [ae_iff.2 (harmonicMeasure_frontier_compl hV hp.1)] with y hy
    have hyS : y ∈ sphere 0 R := by rwa [frontier_ball _ hR.ne'] at hy
    exact hM y hyS
  let K : Kernel (Ambient 3) (Ambient 3) :=
    ⟨harmonicMeasure V, Measure.measurable_of_measurable_coe _
      (fun _ hA ↦ measurable_harmonicMeasure_apply hV hA)⟩
  let : IsMarkovKernel K := ⟨fun x ↦ harmonicMeasure_isProbabilityMeasure (by decide) x hV hVB⟩
  let ν := harmonicMeasure D p
  let : IsProbabilityMeasure ν := harmonicMeasure_isProbabilityMeasure (by decide) p hD hDB
  let κ := Kernel.const Unit ν
  have hEq : harmonicMeasure V p = (K ∘ₖ κ) () := Measure.ext fun A hA ↦ by
    rw [harmonicMeasure_nested_apply (by decide) p hD hV inter_subset_left hVB hA,
      Kernel.comp_apply' _ _ _ hA]
    rfl
  have hNest : (∫ y, f y ∂harmonicMeasure V p) =
      ∫ x, ∫ y, f y ∂harmonicMeasure V x ∂ν := by
    rw [hEq, Kernel.integral_comp (hEq ▸ hFint)]
    rfl
  rw [hUmean, hNest]
  apply integral_congr_ae
  filter_upwards [ae_iff.2 (harmonicMeasure_frontier_compl hD hp)] with x hx
  have hDle : D ⊆ {y | 0 ≤ normal y} := fun y hy ↦ (show 0 < normal y from hy.2).le
  have hxge : 0 ≤ normal x :=
    (closure_minimal hDle (isClosed_le continuous_const normal.continuous)) hx.1
  by_cases hxV : x ∈ V
  · have hxle : normal x ≤ 0 := by
      by_contra! hxpos
      exact hx.2 (hD.interior_eq.symm ▸ (show x ∈ D from ⟨hxV, hxpos⟩))
    have hz := le_antisymm hxle hxge
    rw [hZero x hz, hPlane x hxV hz]
  · rw [harmonicMeasure_of_notMem hV hxV, integral_dirac f x]
    exact (ite_eq_left hxge).symm



/-- The signed height relative to the reflecting plate. -/
def plateHeight (n : Ambient 3) : Ambient 3 →L[ℝ] ℝ := innerSL ℝ n

@[simp] theorem plateHeight_apply (n x : Ambient 3) : plateHeight n x = ⟪x, n⟫_ℝ :=
  real_inner_comm x n

private theorem plateReflection_eq_self {n : Ambient 3} (hn : ‖n‖ = 1)
    (x : Ambient 3) (hx : plateHeight n x = 0) : plateReflection n x = x := by
  simp [plateReflection_apply hn, show ⟪x, n⟫_ℝ = 0 by simpa using hx]

private theorem plateHeight_reflection {n : Ambient 3} (hn : ‖n‖ = 1) (x : Ambient 3) :
    plateHeight n (plateReflection n x) = -plateHeight n x := by
  simp only [plateHeight_apply, plateReflection_apply hn, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn]
  ring

/-- The difference of the ball kernels for the direct and reflected sphere poles. -/
def reflectedBallPoissonIntegral (R : ℝ) (n : Ambient 3) (u : Ambient 3 → ℝ)
    (p : Ambient 3) : ℝ :=
  ∫ z in upperHemisphere n,
    (ballPoissonKernel R p (R • (z : Ambient 3)) -
      ballPoissonKernel R p (reflectPole n (R • (z : Ambient 3)))) *
      u (R • (z : Ambient 3)) ∂unitSphereProbability 3

/-- Express the Poisson integral of the odd extension using only upper hemisphere data. -/
theorem ballPoissonIntegral_oddHalfBallData_eq_reflected {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    {p : Ambient 3} (hp : p ∈ ball 0 R) :
    ballPoissonIntegral R (oddHalfBallData (plateReflection n) (plateHeight n) u) p =
      reflectedBallPoissonIntegral R n u p := by
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  have hg : Continuous g := continuous_oddHalfBallData (plateReflection_eq_self hn) hu hZero
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hi : Integrable (fun z : UnitSphere 3 => ballPoissonKernel R p (R • (z : Ambient 3)) *
      g (R • (z : Ambient 3))) (unitSphereProbability 3) :=
    ((continuous_ballPoissonKernel_scale hR hp).mul
      (hg.comp (continuous_subtype_val.const_smul R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold ballPoissonIntegral reflectedBallPoissonIntegral
  rw [integral_mul_odd_eq_upperHemisphere_scaled hn hi
    (oddHalfBallData_reflect (plateReflection_plateReflection n) (plateHeight_reflection hn) hZero)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_upperHemisphere n)] with z hz
  have hz0 : 0 < ⟪(z : Ambient 3), n⟫_ℝ := hz
  have hNonneg : 0 ≤ plateHeight n (R • (z : Ambient 3)) := by
    rw [plateHeight_apply, real_inner_smul_left]
    exact mul_nonneg hR.le hz0.le
  simp only [plateReflection_eq_reflectPole hn, g, oddHalfBallData, ite_eq_left hNonneg]

private theorem ballPoissonKernel_plateReflection {n : Ambient 3}
    (R : ℝ) (p ξ : Ambient 3) :
    ballPoissonKernel R (plateReflection n p) ξ =
      ballPoissonKernel R p (plateReflection n ξ) := by
  have h : ‖plateReflection n p - ξ‖ = ‖p - plateReflection n ξ‖ := by
    rw [← (plateReflection n).norm_map (p - plateReflection n ξ), map_sub,
      plateReflection_plateReflection]
  simp only [ballPoissonKernel, (plateReflection n).norm_map, h]

private theorem reflectedBallPoissonIntegral_reflect (R : ℝ) {n : Ambient 3} (hn : ‖n‖ = 1)
    (u : Ambient 3 → ℝ) (p : Ambient 3) :
    reflectedBallPoissonIntegral R n u (plateReflection n p) =
      -reflectedBallPoissonIntegral R n u p := by
  unfold reflectedBallPoissonIntegral
  rw [← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  simp only [← plateReflection_eq_reflectPole hn, ballPoissonKernel_plateReflection,
    plateReflection_plateReflection]
  ring

private theorem reflectedBallPoissonIntegral_eq_zero_on_plate (R : ℝ) {n : Ambient 3}
    (hn : ‖n‖ = 1) (u : Ambient 3 → ℝ) {p : Ambient 3} (hp : plateHeight n p = 0) :
    reflectedBallPoissonIntegral R n u p = 0 := by
  have h := reflectedBallPoissonIntegral_reflect R hn u p
  rw [plateReflection_eq_self hn p hp] at h
  linarith

/-- A continuous, flat-zero harmonic half-ball profile has the reflected Poisson formula
throughout the full ball after odd extension. -/
theorem oddHalfBallData_eq_reflectedBallPoissonIntegral {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    {p : Ambient 3} (hp : p ∈ ball 0 R) :
    oddHalfBallData (plateReflection n) (plateHeight n) u p =
      reflectedBallPoissonIntegral R n u p := by
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  have hg : Continuous g := continuous_oddHalfBallData (plateReflection_eq_self hn) hu hZero
  have hLaw {x : Ambient 3} (hx : x ∈ ball 0 R) :
      (∫ y, g y ∂harmonicMeasure (ball 0 R) x) =
        reflectedBallPoissonIntegral R n u x :=
    (integral_harmonicMeasure_ball_eq_ballPoissonIntegral hR hx hg).trans
      (ballPoissonIntegral_oddHalfBallData_eq_reflected hR hn hu hZero hx)
  have hPlane (x : Ambient 3) (hx : x ∈ ball 0 R) (hxn : plateHeight n x = 0) :
      (∫ y, g y ∂harmonicMeasure (ball 0 R) x) = 0 :=
    (hLaw hx).trans (reflectedBallPoissonIntegral_eq_zero_on_plate R hn u hxn)
  have hUpper (x : Ambient 3) (hx : x ∈ ball 0 R) (hxn : 0 < plateHeight n x) :
      u x = reflectedBallPoissonIntegral R n u x :=
    (integral_oddHalfBallData_eq_of_plane_zero hR (plateReflection_eq_self hn) hu hu0
      hZero hC hLap hPlane ⟨hx, hxn⟩).trans (hLaw hx)
  rcases lt_trichotomy (plateHeight n p) 0 with hNeg | h0 | hPos
  · have hp' : plateReflection n p ∈ ball 0 R := by
      simpa only [mem_ball, dist_zero_right, (plateReflection n).norm_map] using hp
    have hPos' : 0 < plateHeight n (plateReflection n p) := by
      rw [plateHeight_reflection hn]
      exact neg_pos.mpr hNeg
    rw [oddHalfBallData, ite_eq_right (not_le.mpr hNeg), hUpper _ hp' hPos',
      reflectedBallPoissonIntegral_reflect R hn]
    simp
  · rw [oddHalfBallData, ite_eq_left h0.ge, hZero _ h0,
      reflectedBallPoissonIntegral_eq_zero_on_plate R hn u h0]
  · rw [oddHalfBallData, ite_eq_left hPos.le, hUpper p hp hPos]


/-- Differentiate a weighted integral using continuity of the integrand and its parameter
derivative on a compact product neighborhood. The measure may be a restriction to any
measurable part of the compact parameter space. -/
private theorem hasDerivAt_integral_mul_of_continuousOn_prod
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {t₀ ε : ℝ} (hε : 0 < ε)
    {Φ φ : ℝ → X → ℝ} {w : X → ℝ} (hw : Continuous w)
    (hΦ : ContinuousOn (fun q : ℝ × X ↦ Φ q.1 q.2) (closedBall t₀ ε ×ˢ univ))
    (hφ : ContinuousOn (fun q : ℝ × X ↦ φ q.1 q.2) (closedBall t₀ ε ×ˢ univ))
    (hDeriv : ∀ t ∈ ball t₀ ε, ∀ y, HasDerivAt (fun s ↦ Φ s y) (φ t y) t) :
    HasDerivAt (fun t ↦ ∫ y, Φ t y * w y ∂μ) (∫ y, φ t₀ y * w y ∂μ) t₀ := by
  let F : ℝ → X → ℝ := fun t y ↦ Φ t y * w y
  let F' : ℝ → X → ℝ := fun t y ↦ φ t y * w y
  let S : Set (ℝ × X) := closedBall t₀ ε ×ˢ univ
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_univ
  have hF : ContinuousOn (fun q : ℝ × X ↦ F q.1 q.2) S :=
    hΦ.mul (hw.comp continuous_snd).continuousOn
  have hF' : ContinuousOn (fun q : ℝ × X ↦ F' q.1 q.2) S :=
    hφ.mul (hw.comp continuous_snd).continuousOn
  have hSection {G : ℝ → X → ℝ} (hG : ContinuousOn (fun q : ℝ × X ↦ G q.1 q.2) S)
      {t : ℝ} (ht : t ∈ closedBall t₀ ε) : Continuous (G t) :=
    hG.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  have ht₀ : t₀ ∈ closedBall t₀ ε := mem_closedBall_self hε.le
  obtain ⟨B, hB⟩ := (hS.image_of_continuousOn hF').isBounded.exists_norm_le
  have hBound (y : X) (t : ℝ) (ht : t ∈ ball t₀ ε) : ‖F' t y‖ ≤ B :=
    hB _ ⟨(t, y), ⟨ball_subset_closedBall ht, mem_univ _⟩, rfl⟩
  have hMeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    (show ∀ᶠ t in 𝓝 t₀, t ∈ closedBall t₀ ε from closedBall_mem_nhds _ hε).mono
      fun _ ht ↦ (hSection hF ht).aestronglyMeasurable
  have hInt : Integrable (F t₀) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      ((hSection hF ht₀).continuousOn.integrableOn_compact (μ := μ) isCompact_univ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds _ hε)
    hMeas hInt (F' := F') (hSection hF' ht₀).aestronglyMeasurable
    (Eventually.of_forall hBound) (integrable_const B)
    (Eventually.of_forall fun y t ht ↦ (hDeriv t ht y).mul_const (w y))).2

/-- A jointly C¹ ambient integrand provides the continuous parameter derivatives needed
for differentiation under a weighted integral over a compact space. -/
private theorem hasDerivAt_integral_mul_of_contDiffOn
    {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {t₀ ε : ℝ} (hε : 0 < ε)
    {ξ : X → E} (hξ : Continuous ξ) {w : X → ℝ} (hw : Continuous w)
    {F : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U)
    (hIn : ∀ t ∈ closedBall t₀ ε, ∀ y, (t, ξ y) ∈ U)
    {ψ : X → ℝ}
    (hψ : ∀ y, HasDerivAt (fun t ↦ F (t, ξ y)) (ψ y) t₀) :
    HasDerivAt (fun t ↦ ∫ y, F (t, ξ y) * w y ∂μ) (∫ y, ψ y * w y ∂μ) t₀ := by
  let Q : ℝ × X → ℝ × E := fun q ↦ (q.1, ξ q.2)
  let φ : ℝ → X → ℝ := fun t y ↦ fderiv ℝ F (t, ξ y) (1, 0)
  have hQ : Continuous Q := continuous_fst.prodMk (hξ.comp continuous_snd)
  have hQU : MapsTo Q (closedBall t₀ ε ×ˢ univ) U :=
    fun q hq ↦ hIn q.1 hq.1 q.2
  have hΦ : ContinuousOn (fun q : ℝ × X ↦ F (q.1, ξ q.2)) (closedBall t₀ ε ×ˢ univ) :=
    hF.continuousOn.comp hQ.continuousOn hQU
  have hφ : ContinuousOn (fun q : ℝ × X ↦ φ q.1 q.2) (closedBall t₀ ε ×ˢ univ) := by
    have hFd := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    exact (hFd.clm_apply continuousOn_const).comp hQ.continuousOn hQU
  have hD (t : ℝ) (ht : t ∈ ball t₀ ε) (y : X) :
      HasDerivAt (fun s ↦ F (s, ξ y)) (φ t y) t := by
    have hUty := hIn t (ball_subset_closedBall ht) y
    have hFty := ((hF.contDiffAt (hU.mem_nhds hUty)).differentiableAt (by decide)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ ↦ (s, ξ y)) hFty
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (ξ y)))
  have hEq : φ t₀ = ψ := funext fun y ↦ (hD t₀ (mem_ball_self hε) y).unique (hψ y)
  have h := hasDerivAt_integral_mul_of_continuousOn_prod hε hw hΦ hφ hD (μ := μ)
  rw [hEq] at h
  exact h
/-- The normal derivative passes through a weighted integral of the odd Poisson kernel.
This applies in particular when `s` is the upper hemisphere. -/
theorem hasDerivAt_integral_oddBallPoissonNormal_eq_plateKernel
    {x n : Ambient 3} {R : ℝ} (hR : 0 < R) (hn : ‖n‖ = 1)
    (hx : ⟪x, n⟫_ℝ = 0) (hinside : ‖x‖ < R)
    (s : Set (UnitSphere 3)) {f : Ambient 3 → ℝ} (hf : Continuous f) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ z in s,
        (ballPoissonKernel R (x + t • n) (R • (z : Ambient 3)) -
          ballPoissonKernel R (x + t • n) (reflectPole n (R • (z : Ambient 3)))) *
          f (R • (z : Ambient 3)) ∂unitSphereProbability 3)
      (∫ z in s,
        (6 * ⟪R • (z : Ambient 3), n⟫_ℝ / R ^ 2 *
          platePoissonNormalKernel (R⁻¹ • x)
            (R⁻¹ • (R • (z : Ambient 3) - ⟪R • (z : Ambient 3), n⟫_ℝ • n))) *
          f (R • (z : Ambient 3)) ∂unitSphereProbability 3) 0 := by
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let := unitSphereProbability_three
  let ξ : UnitSphere 3 → Ambient 3 := fun z ↦ R • (z : Ambient 3)
  have hξ : Continuous ξ := continuous_subtype_val.const_smul R
  have hξNorm (z : UnitSphere 3) : ‖ξ z‖ = R := by
    rw [show ξ z = R • (z : Ambient 3) from rfl, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.1 z.property, mul_one]
  have hReflectNorm (v : Ambient 3) : ‖reflectPole n v‖ = ‖v‖ := by
    rw [← plateReflection_eq_reflectPole hn, (plateReflection n).norm_map]
  let G : ℝ × Ambient 3 → Ambient 3 := fun q ↦ x + q.1 • n
  let P : ℝ × Ambient 3 → Ambient 3 := fun q ↦ reflectPole n q.2
  let U : Set (ℝ × Ambient 3) := {q | G q ≠ q.2} ∩ {q | G q ≠ P q}
  let F : ℝ × Ambient 3 → ℝ := fun q ↦ ballPoissonKernel R (G q) q.2 -
    ballPoissonKernel R (G q) (P q)
  have hG : ContDiff ℝ 1 G := contDiff_const.add (contDiff_fst.smul contDiff_const)
  have hP : ContDiff ℝ 1 P := by
    change ContDiff ℝ 1 (fun q : ℝ × Ambient 3 ↦ reflectPole n q.2)
    unfold reflectPole
    exact contDiff_snd.sub
      ((contDiff_const.mul (contDiff_snd.inner ℝ contDiff_const)).smul contDiff_const)
  have hU : IsOpen U :=
    (isOpen_ne_fun hG.continuous continuous_snd).inter (isOpen_ne_fun hG.continuous hP.continuous)
  have hKernel {q : ℝ × Ambient 3} {Q : ℝ × Ambient 3 → Ambient 3}
      (hQ : ContDiff ℝ 1 Q) (hneq : G q ≠ Q q) :
      ContDiffAt ℝ 1 (fun p ↦ ballPoissonKernel R (G p) (Q p)) q := by
    have hDen := (hG.contDiffAt.sub hQ.contDiffAt).norm ℝ (sub_ne_zero.mpr hneq)
    exact (contDiffAt_const.sub ((hG.contDiffAt.norm_sq ℝ).div_const _)).mul
      ((contDiffAt_const.div hDen (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hneq))).pow 3)
  have hF : ContDiffOn ℝ 1 F U :=
    fun q hq ↦ ((hKernel contDiff_snd hq.1).sub (hKernel hP hq.2)).contDiffWithinAt
  let ε : ℝ := (R - ‖x‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hinside)
  have hIn (t : ℝ) (ht : t ∈ closedBall 0 ε) (z : UnitSphere 3) : (t, ξ z) ∈ U := by
    have ht' : ‖t‖ ≤ ε := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hg : ‖G (t, ξ z)‖ < R := calc
      ‖G (t, ξ z)‖ ≤ ‖x‖ + ‖t • n‖ := norm_add_le _ _
      _ = ‖x‖ + ‖t‖ := by rw [norm_smul, hn, mul_one]
      _ < R := by
        change ‖t‖ ≤ (R - ‖x‖) / 2 at ht'
        linarith
    refine ⟨?_, ?_⟩
    · change G (t, ξ z) ≠ ξ z
      intro he
      exact (ne_of_lt hg) (he ▸ hξNorm z)
    · change G (t, ξ z) ≠ reflectPole n (ξ z)
      intro he
      exact (ne_of_lt hg) (he ▸ (hReflectNorm (ξ z)).trans (hξNorm z))
  exact hasDerivAt_integral_mul_of_contDiffOn hε hξ (hf.comp hξ) hU hF hIn
    (fun z ↦ hasDerivAt_oddBallPoissonNormal_eq_plateKernel hR hn hx (hξNorm z) hinside)



/-- The horizontal part of a unit-sphere direction, in normalized coordinates. -/
def platePoleDirection (R : ℝ) (n : Ambient 3) (z : UnitSphere 3) : Ambient 3 :=
  R⁻¹ • (R • (z : Ambient 3) - ⟪R • (z : Ambient 3), n⟫_ℝ • n)

theorem norm_platePoleDirection_le_one {R : ℝ} (hR : 0 < R) {n : Ambient 3}
    (hn : ‖n‖ = 1) (z : UnitSphere 3) : ‖platePoleDirection R n z‖ ≤ 1 := by
  apply norm_normalizedTangentialPole_le_one hR hn
  rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 z.property, mul_one]

/-- The density which weights upper hemisphere data by the pole height. -/
def reflectedNormalWeight (R : ℝ) (n : Ambient 3) (u : Ambient 3 → ℝ) (z : UnitSphere 3) : ℝ :=
  6 * ⟪R • (z : Ambient 3), n⟫_ℝ / R ^ 2 * u (R • (z : Ambient 3))

/-- The mixing law of the Poisson normal derivative for centrally normalized data. -/
def reflectedNormalMeasure (R : ℝ) (n : Ambient 3) (u : Ambient 3 → ℝ) :
    Measure (UnitSphere 3) :=
  ((unitSphereProbability 3).restrict (upperHemisphere n)).withDensity
    (fun z => ENNReal.ofReal (reflectedNormalWeight R n u z))

/-- The odd extension's normal derivative is the reflected Poisson derivative integrated
against the original upper hemisphere values. -/
theorem hasDerivAt_oddHalfBallData_normal {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    {x : Ambient 3} (hx : plateHeight n x = 0) (hxR : x ∈ ball 0 R) :
    HasDerivAt (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (x + t • n))
      (∫ z in upperHemisphere n, reflectedNormalWeight R n u z *
        platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z) ∂unitSphereProbability 3)
      0 := by
  have hxNorm : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hxR
  have h := hasDerivAt_integral_oddBallPoissonNormal_eq_plateKernel hR hn
    (by simpa using hx) hxNorm (upperHemisphere n) hu
  have hCenter : Continuous (fun t : ℝ => x + t • n) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, x + t • n ∈ ball 0 R :=
    (hCenter.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show x + (0 : ℝ) • n ∈ ball 0 R by simpa using hxR)))
  have hEq : (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (x + t • n))
      =ᶠ[𝓝 0] (fun t : ℝ => reflectedBallPoissonIntegral R n u (x + t • n)) :=
    hNear.mono fun _ ht => oddHalfBallData_eq_reflectedBallPoissonIntegral
      hR hn hu hu0 hZero hC hLap ht
  have hWeighted :
      (∫ z in upperHemisphere n, (6 * ⟪R • (z : Ambient 3), n⟫_ℝ / R ^ 2 *
        platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z)) *
        u (R • (z : Ambient 3)) ∂unitSphereProbability 3) =
      ∫ z in upperHemisphere n, reflectedNormalWeight R n u z *
        platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z) ∂unitSphereProbability 3 := by
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only [reflectedNormalWeight]
    ring
  change HasDerivAt (fun t : ℝ => reflectedBallPoissonIntegral R n u (x + t • n)) _ 0 at h
  unfold platePoleDirection at hWeighted
  rw [hWeighted] at h
  exact h.congr_of_eventuallyEq hEq

/-- The actual normal derivative of the centrally normalized half-ball profile is a
probability average of the plate kernels, with geometry-only pole directions. -/
theorem oddHalfBallData_normal_probability_average {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0) :
    IsProbabilityMeasure (reflectedNormalMeasure R n u) ∧
      ∀ x ∈ ball 0 R, plateHeight n x = 0 →
        HasDerivAt (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (x + t • n))
          (∫ z, platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z)
            ∂reflectedNormalMeasure R n u) 0 := by
  let σ := (unitSphereProbability 3).restrict (upperHemisphere n)
  let w := reflectedNormalWeight R n u
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hScale : Continuous (fun z : UnitSphere 3 => R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  have hwC : Continuous w :=
    ((continuous_const.mul (hScale.inner continuous_const)).div_const _).mul (hu.comp hScale)
  have hwI : Integrable w σ := hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwNonneg : 0 ≤ᵐ[σ] w := by
    filter_upwards [ae_restrict_mem (measurableSet_upperHemisphere n)] with z hz
    have hz0 : 0 < ⟪(z : Ambient 3), n⟫_ℝ := hz
    dsimp only [w, reflectedNormalWeight]
    rw [real_inner_smul_left]
    exact mul_nonneg (by positivity) (hu0 _)
  have h0 := hasDerivAt_oddHalfBallData_normal hR hn hu hu0 hZero hC hLap
    (x := 0) (by simp) (mem_ball_self hR)
  have hMass : (∫ z, w z ∂σ) = 1 := by
    have hNorm : HasDerivAt (fun t : ℝ =>
        oddHalfBallData (plateReflection n) (plateHeight n) u (0 + t • n)) 1 0 := by
      simpa only [zero_add] using hNormalize
    have h0' : HasDerivAt (fun t : ℝ =>
        oddHalfBallData (plateReflection n) (plateHeight n) u (0 + t • n)) (∫ z, w z ∂σ) 0 := by
      simpa only [smul_zero, platePoissonNormalKernel_zero, mul_one] using h0
    exact h0'.unique hNorm
  constructor
  · refine ⟨?_⟩
    change σ.withDensity (fun z => ENNReal.ofReal (w z)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwI hwNonneg, hMass, ENNReal.ofReal_one]
  · intro x hxR hx
    have hD := hasDerivAt_oddHalfBallData_normal hR hn hu hu0 hZero hC hLap hx hxR
    have hAvg :
        (∫ z, platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z)
          ∂reflectedNormalMeasure R n u) =
        ∫ z, w z * platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z) ∂σ := by
      change (∫ z, platePoissonNormalKernel (R⁻¹ • x) (platePoleDirection R n z)
        ∂σ.withDensity (fun z => ENNReal.ofReal (w z))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hwC.measurable.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [hwNonneg] with z hz
      change (ENNReal.ofReal (w z)).toReal • _ = w z * _
      rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
    rwa [hAvg]


/-- The pointwise plate bounds persist under any probability mixing on the sphere. -/
theorem integral_platePoissonNormalKernel_bounds {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) (μ : Measure (UnitSphere 3)) [IsProbabilityMeasure μ]
    {Y : Ambient 3} {r : ℝ} (hY : ‖Y‖ ≤ r) (hr : r < 1) :
    (1 - r) / (1 + r) ^ 4 ≤
      (∫ z, platePoissonNormalKernel Y (platePoleDirection R n z) ∂μ) ∧
    (∫ z, platePoissonNormalKernel Y (platePoleDirection R n z) ∂μ) ≤
      (1 + r) / (1 - r) ^ 4 := by
  let v := platePoleDirection R n
  let k := fun z => platePoissonNormalKernel Y (v z)
  have hv (z : UnitSphere 3) : ‖v z‖ ≤ 1 := norm_platePoleDirection_le_one hR hn z
  have hBounds (z : UnitSphere 3) := platePoissonNormalKernel_bounds hY hr (hv z)
  have hd (z : UnitSphere 3) : 0 < 1 + ‖Y‖ ^ 2 - 2 * ⟪Y, v z⟫_ℝ := by
    have hI : ⟪Y, v z⟫_ℝ ≤ ‖Y‖ := calc
      _ ≤ ‖Y‖ * ‖v z‖ := real_inner_le_norm Y (v z)
      _ ≤ ‖Y‖ := by simpa using mul_le_mul_of_nonneg_left (hv z) (norm_nonneg Y)
    have ht : 0 < (1 - ‖Y‖) ^ 2 := pow_pos (sub_pos.mpr (hY.trans_lt hr)) 2
    linarith
  have hScale : Continuous (fun z : UnitSphere 3 => R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  have hvC : Continuous v := by
    change Continuous (fun z : UnitSphere 3 => R⁻¹ •
      (R • (z : Ambient 3) - ⟪R • (z : Ambient 3), n⟫_ℝ • n))
    have hHeight : Continuous (fun z : UnitSphere 3 => ⟪R • (z : Ambient 3), n⟫_ℝ) :=
      hScale.inner continuous_const
    have hInv : Continuous (fun _ : UnitSphere 3 => R⁻¹) := continuous_const
    exact hInv.smul (hScale.sub (hHeight.smul continuous_const))
  have hBase : Continuous (fun z => 1 + ‖Y‖ ^ 2 - 2 * ⟪Y, v z⟫_ℝ) :=
    continuous_const.sub (continuous_const.mul (continuous_const.inner hvC))
  have hkC : Continuous k := continuous_const.mul (hBase.rpow_const (fun z => Or.inl (hd z).ne'))
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hi : Integrable k μ :=
    hkC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const ((1 - r) / (1 + r) ^ 4)) hi (fun z => (hBounds z).1)
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const ((1 + r) / (1 - r) ^ 4)) (fun z => (hBounds z).2)

theorem integral_platePoissonNormalKernel_le_128 {R : ℝ} (hR : 0 < R) {n : Ambient 3}
    (hn : ‖n‖ = 1) (μ : Measure (UnitSphere 3)) [IsProbabilityMeasure μ] {Y : Ambient 3}
    (hY : ‖Y‖ ≤ 47 / 74) :
    (∫ z, platePoissonNormalKernel Y (platePoleDirection R n z) ∂μ) ≤ 128 := by
  calc
    _ ≤ (1 + (47 / 74 : ℝ)) / (1 - 47 / 74) ^ 4 :=
      (integral_platePoissonNormalKernel_bounds hR hn μ hY (by norm_num)).2
    _ ≤ _ := by norm_num

theorem one_div_sixteen_le_integral_platePoissonNormalKernel {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) (μ : Measure (UnitSphere 3)) [IsProbabilityMeasure μ]
    {Y : Ambient 3} (hY : ‖Y‖ ≤ 71 / 148) :
    1 / 16 ≤ ∫ z, platePoissonNormalKernel Y (platePoleDirection R n z) ∂μ := by
  calc
    _ ≤ (1 - (71 / 148 : ℝ)) / (1 + 71 / 148) ^ 4 := by norm_num
    _ ≤ _ := (integral_platePoissonNormalKernel_bounds hR hn μ hY (by norm_num)).1


private theorem inverse_three_half_difference {A B lo hi : ℝ}
    (hlo : 0 < lo) (hA : lo ≤ A) (hAB : A ≤ B) (hB : B ≤ hi) :
    (3 / 2 : ℝ) * (B - A) * hi ^ (-(5 : ℝ) / 2) ≤
      A ^ (-(3 : ℝ) / 2) - B ^ (-(3 : ℝ) / 2) ∧
    A ^ (-(3 : ℝ) / 2) - B ^ (-(3 : ℝ) / 2) ≤
      (3 / 2 : ℝ) * (B - A) * lo ^ (-(5 : ℝ) / 2) := by
  rcases hAB.eq_or_lt with rfl | hlt
  · simp
  let f (s : ℝ) := s ^ (-(3 : ℝ) / 2)
  have hposA := hlo.trans_le hA
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt f ((-(3 : ℝ) / 2) * s ^ (-(5 : ℝ) / 2)) s := by
    convert Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hs.ne') using 1
    rw [show (-(3 : ℝ) / 2 - 1) = -(5 : ℝ) / 2 by norm_num]
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope f hlt
    (fun s hs => (hd s (hposA.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (hposA.trans hs.1)).differentiableAt.differentiableWithinAt)
  have hloc : lo ≤ c := hA.trans hc.1.le
  have hchi : c ≤ hi := hc.2.le.trans hB
  have hposc : 0 < c := hlo.trans_le hloc
  rw [(hd c hposc).deriv] at hMVT
  have hdiff : f A - f B = (3 / 2 : ℝ) * (B - A) * c ^ (-(5 : ℝ) / 2) := by
    calc
      _ = -((-(3 : ℝ) / 2 * c ^ (-(5 : ℝ) / 2)) * (B - A)) := by
        linarith [(eq_div_iff (sub_pos.mpr hlt).ne').mp hMVT]
      _ = _ := by ring_nf
  change _ ≤ f A - f B ∧ f A - f B ≤ _
  rw [hdiff]
  have hcoef : 0 ≤ (3 / 2 : ℝ) * (B - A) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hposc hchi (by norm_num)) hcoef,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlo hloc (by norm_num)) hcoef⟩

private theorem normalizedSquaredDistance_bounds {R : ℝ} {y ξ : Ambient 3}
    (hR : 0 < R) (hξ : ‖ξ‖ = R) (hy : ‖y‖ / R < 1) :
    (1 - ‖y‖ / R) ^ 2 ≤ ‖y - ξ‖ ^ 2 / R ^ 2 ∧
      ‖y - ξ‖ ^ 2 / R ^ 2 ≤ (1 + ‖y‖ / R) ^ 2 := by
  have hlo : R - ‖y‖ ≤ ‖y - ξ‖ := by
    simpa [hξ, norm_sub_rev] using norm_sub_norm_le ξ y
  have hhi : ‖y - ξ‖ ≤ R + ‖y‖ := by simpa [hξ, add_comm] using norm_sub_le y ξ
  have hlo' : 1 - ‖y‖ / R ≤ ‖y - ξ‖ / R := by
    simpa [sub_div, hR.ne'] using div_le_div_of_nonneg_right hlo hR.le
  have hhi' : ‖y - ξ‖ / R ≤ 1 + ‖y‖ / R := by
    simpa [add_div, hR.ne'] using div_le_div_of_nonneg_right hhi hR.le
  rw [← div_pow]
  exact ⟨pow_le_pow_left₀ (sub_nonneg.mpr hy.le) hlo' 2,
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) hhi' 2⟩

/-- The reflected kernel divided by the observation height has explicit two-sided radial bounds. -/
theorem reflectedKernel_div_height_bounds {R r : ℝ} {y n ξ : Ambient 3}
    (hR : 0 < R) (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = R)
    (ha : 0 < ⟪y, n⟫_ℝ) (hb : 0 ≤ ⟪ξ, n⟫_ℝ) (hy : ‖y‖ / R ≤ r) (hr : r < 1) :
    (6 * ⟪ξ, n⟫_ℝ / R ^ 2) * ((1 - r) / (1 + r) ^ 4) ≤
      (ballPoissonKernel R y ξ - ballPoissonKernel R y (reflectPole n ξ)) / ⟪y, n⟫_ℝ ∧
    (ballPoissonKernel R y ξ - ballPoissonKernel R y (reflectPole n ξ)) / ⟪y, n⟫_ℝ ≤
      (6 * ⟪ξ, n⟫_ℝ / R ^ 2) * ((1 + r) / (1 - r) ^ 4) := by
  let a := ⟪y, n⟫_ℝ
  let b := ⟪ξ, n⟫_ℝ
  let t := ‖y‖ / R
  let A := ‖y - ξ‖ ^ 2 / R ^ 2
  let B := ‖y - reflectPole n ξ‖ ^ 2 / R ^ 2
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) hR.le
  have htr : t ≤ r := hy
  have ht1 : t < 1 := htr.trans_lt hr
  have hr0 : 0 ≤ r := ht.trans htr
  have hm : 0 < 1 - t := sub_pos.mpr ht1
  have hp : 0 < 1 + t := by positivity
  have hf : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_pos hm hp]
  have hξ' : ‖reflectPole n ξ‖ = R := by
    rw [← plateReflection_eq_reflectPole hn, (plateReflection n).norm_map, hξ]
  have hdist : B - A = 4 * a * b / R ^ 2 := by
    dsimp [A, B, a, b]
    rw [← sub_div, norm_sub_sq_real, norm_sub_sq_real, hξ', hξ]
    simp only [reflectPole, inner_sub_right, real_inner_smul_right]
    ring_nf
  have hAB : A ≤ B := sub_nonneg.mp (by rw [hdist]; positivity)
  have hABbound := inverse_three_half_difference (pow_pos hm 2)
    (normalizedSquaredDistance_bounds hR hξ ht1).1 hAB
    (normalizedSquaredDistance_bounds hR hξ' ht1).2
  have hquot (q : ℝ) : (1 - t ^ 2) * ((3 / 2 : ℝ) * (B - A) * q) / a =
      (6 * b / R ^ 2) * ((1 - t ^ 2) * q) := by
    have ha0 : a ≠ 0 := ha.ne'
    rw [hdist]
    field_simp [ha0, hR.ne']
    ring_nf
  have hlo := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hABbound.1 hf) ha.le
  have hhi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hABbound.2 hf) ha.le
  change _ / a ≤ _ / a at hlo hhi
  rw [hquot, square_rpow_neg_five_half hp.le] at hlo
  rw [hquot, square_rpow_neg_five_half hm.le] at hhi
  have heqp : (1 - t ^ 2) * ((1 + t) ^ 5)⁻¹ = (1 - t) / (1 + t) ^ 4 := by
    field_simp
    ring_nf
  have heqm : (1 - t ^ 2) * ((1 - t) ^ 5)⁻¹ = (1 + t) / (1 - t) ^ 4 := by
    field_simp
    ring_nf
  rw [heqp] at hlo
  rw [heqm] at hhi
  have hN : 1 - ‖y‖ ^ 2 / R ^ 2 = 1 - t ^ 2 := by dsimp [t]; rw [div_pow]
  unfold ballPoissonKernel
  rw [div_pow_three_eq_rpow hR (norm_nonneg (y - ξ)),
    div_pow_three_eq_rpow hR (norm_nonneg (y - reflectPole n ξ)), hN, ← mul_sub]
  have hcoef : 0 ≤ 6 * b / R ^ 2 := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ hcoef).trans hlo
    gcongr
  · refine hhi.trans (mul_le_mul_of_nonneg_left ?_ hcoef)
    gcongr

theorem reflectedKernel_upper_constant_at_39_div_74 :
    (1 / 32 : ℝ) * ((1 + 39 / 74) / (1 - 39 / 74) ^ 4) ≤ 2 := by norm_num


/-- Brownian exit through the upper spherical cap is given by the difference of the direct
and reflected Poisson kernels integrated over the upper hemisphere. -/
theorem harmonicMeasure_halfBall_cap_eq_reflected {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {p : Ambient 3}
    (hp : p ∈ ball 0 R ∩ {x | 0 < plateHeight n x}) :
    (harmonicMeasure (ball 0 R ∩ {x | 0 < plateHeight n x}) p).real
        (sphere 0 R ∩ {x | 0 < plateHeight n x}) =
      reflectedBallPoissonIntegral R n (fun _ ↦ 1) p := by
  let V := ball (0 : Ambient 3) R
  let A : Set (Ambient 3) := {x | 0 < plateHeight n x}
  let D := V ∩ A
  let cap := sphere (0 : Ambient 3) R ∩ A
  let f (x : Ambient 3) : ℝ := if 0 < plateHeight n x then 1
    else if plateHeight n x < 0 then -1 else 0
  have hA : IsOpen A := isOpen_lt continuous_const (plateHeight n).continuous
  have hV : IsOpen V := isOpen_ball
  have hD : IsOpen D := hV.inter hA
  have hVB : Bornology.IsBounded V := isBounded_ball
  have hDB : Bornology.IsBounded D := hVB.subset inter_subset_left
  have hcap : MeasurableSet cap := isClosed_sphere.measurableSet.inter hA.measurableSet
  have hf : Measurable f := measurable_const.ite hA.measurableSet <|
    measurable_const.ite (isOpen_lt (plateHeight n).continuous continuous_const).measurableSet measurable_const
  have hfBound (x : Ambient 3) : ‖f x‖ ≤ 1 := by unfold f; split_ifs <;> norm_num
  have hOdd (x : Ambient 3) : f (plateReflection n x) = -f x := by
    unfold f
    rw [plateHeight_reflection hn x]
    rcases lt_trichotomy (plateHeight n x) 0 with hh | hh | hh
    · rw [ite_eq_left (neg_pos.mpr hh), ite_eq_right (not_lt.mpr hh.le), ite_eq_left hh, neg_neg]
    · simp only [hh, neg_zero, lt_irrefl, ite_false]
    · rw [ite_eq_right (not_lt.mpr (neg_neg_of_pos hh).le),
        ite_eq_left (neg_neg_of_pos hh), ite_eq_left hh]
  have hLaw (x : Ambient 3) (hx : x ∈ V) :
      (∫ y, f y ∂harmonicMeasure V x) = reflectedBallPoissonIntegral R n (fun _ ↦ 1) x := by
    let μ := unitSphereProbability 3
    let ξ (z : UnitSphere 3) : Ambient 3 := R • (z : Ambient 3)
    let K (z : UnitSphere 3) := ballPoissonKernel R x (ξ z)
    have hξ : Continuous ξ := continuous_subtype_val.const_smul R
    have hKc : Continuous K := continuous_ballPoissonKernel_scale hR hx
    have hKpos (z : UnitSphere 3) : 0 ≤ K z := ballPoissonKernel_nonneg hx _
    let := unitSphereProbability_three
    let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    have hKi : Integrable K μ := hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hInt : Integrable (fun z : UnitSphere 3 ↦ ballPoissonKernel R x (ξ z) * f (ξ z)) μ := by
      apply hKi.mono' (hKc.measurable.mul (hf.comp hξ.measurable)).aestronglyMeasurable
      exact ae_of_all _ fun z ↦ by
        change ‖K z * f (ξ z)‖ ≤ K z
        rw [norm_mul, Real.norm_of_nonneg (hKpos z)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hfBound (ξ z)) (hKpos z)
    have hKernel : (∫ y, f y ∂harmonicMeasure V x) = ∫ z, K z * f (ξ z) ∂μ := by
      change (∫ y, f y ∂harmonicMeasure (ball 0 R) x) = _
      rw [harmonicMeasure_ball_eq_map_withDensity_ballPoissonKernel hR hx]
      change (∫ y, f y ∂(μ.withDensity (fun z ↦ ENNReal.ofReal (K z))).map ξ) = _
      rw [integral_map hξ.measurable.aemeasurable hf.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hKc.measurable.ennreal_ofReal
          (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by
        change (ENNReal.ofReal (K z)).toReal • f (ξ z) = K z * f (ξ z)
        rw [ENNReal.toReal_ofReal (hKpos z), smul_eq_mul]
    rw [hKernel, reflectedBallPoissonIntegral]
    change (∫ z, ballPoissonKernel R x (R • (z : Ambient 3)) * f (R • (z : Ambient 3)) ∂μ) = _
    rw [integral_mul_odd_eq_upperHemisphere_scaled hn hInt hOdd]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_upperHemisphere n)] with z hz
    have hz' : 0 < plateHeight n (R • (z : Ambient 3)) := by
      rw [plateHeight_apply, real_inner_smul_left]
      exact mul_pos hR hz
    simp only [f, ite_eq_left hz', plateReflection_eq_reflectPole hn]
  have hPlane (x : Ambient 3) (hx : x ∈ V) (hz : plateHeight n x = 0) :
      (∫ y, f y ∂harmonicMeasure V x) = 0 :=
    (hLaw x hx).trans (reflectedBallPoissonIntegral_eq_zero_on_plate R hn (fun _ ↦ 1) hz)
  let ν := harmonicMeasure D p
  let : IsProbabilityMeasure ν := harmonicMeasure_isProbabilityMeasure (by decide) p hD hDB
  let : IsProbabilityMeasure (harmonicMeasure V p) :=
    harmonicMeasure_isProbabilityMeasure (by decide) p hV hVB
  have hFint : Integrable f (harmonicMeasure V p) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hfBound)
  let K : Kernel (Ambient 3) (Ambient 3) :=
    ⟨harmonicMeasure V, Measure.measurable_of_measurable_coe _
      (fun _ hB ↦ measurable_harmonicMeasure_apply hV hB)⟩
  let : IsMarkovKernel K := ⟨fun x ↦ harmonicMeasure_isProbabilityMeasure (by decide) x hV hVB⟩
  let κ := Kernel.const Unit ν
  have hEq : harmonicMeasure V p = (K ∘ₖ κ) () := Measure.ext fun B hB ↦ by
    rw [harmonicMeasure_nested_apply (by decide) p hD hV inter_subset_left hVB hB,
      Kernel.comp_apply' _ _ _ hB]
    rfl
  have hNest : (∫ y, f y ∂harmonicMeasure V p) =
      ∫ x, ∫ y, f y ∂harmonicMeasure V x ∂ν := by
    rw [hEq, Kernel.integral_comp (hEq ▸ hFint)]
    rfl
  change ν.real cap = _
  rw [← hLaw p hp.1, hNest, ← integral_indicator_one hcap]
  apply integral_congr_ae
  filter_upwards [ae_iff.2 (harmonicMeasure_frontier_compl hD hp)] with x hx
  have hDle : D ⊆ {y | 0 ≤ plateHeight n y} := fun y hy ↦ (show 0 < plateHeight n y from hy.2).le
  have hxge : 0 ≤ plateHeight n x :=
    (closure_minimal hDle (isClosed_le continuous_const (plateHeight n).continuous)) hx.1
  by_cases hxV : x ∈ V
  · have hxn : plateHeight n x = 0 := by
      apply le_antisymm _ hxge
      by_contra! hxpos
      exact hx.2 (hD.interior_eq.symm ▸ (show x ∈ D from ⟨hxV, hxpos⟩))
    have hNot : x ∉ cap := by
      intro hxC
      have hh : 0 < plateHeight n x := hxC.2
      rw [hxn] at hh
      exact (lt_irrefl 0) hh
    rw [hPlane x hxV hxn, indicator_of_notMem hNot]
  · have hxcl : x ∈ closure V := closure_mono inter_subset_left hx.1
    have hxS : x ∈ sphere 0 R := by
      rw [← frontier_ball _ hR.ne']
      exact ⟨hxcl, hV.interior_eq.symm ▸ hxV⟩
    rw [harmonicMeasure_of_notMem hV hxV, integral_dirac f x]
    by_cases hxpos : 0 < plateHeight n x
    · rw [indicator_of_mem (show x ∈ cap from ⟨hxS, hxpos⟩)]
      simp only [f, ite_eq_left hxpos, Pi.one_apply]
    · have hNot : x ∉ cap := fun hxC ↦ hxpos hxC.2
      rw [indicator_of_notMem hNot]
      simp only [f, ite_eq_right hxpos, ite_eq_right (not_lt.mpr hxge)]


private theorem continuous_reflectedNormalWeight (R : ℝ) (n : Ambient 3) {u : Ambient 3 → ℝ}
    (hu : Continuous u) : Continuous (reflectedNormalWeight R n u) := by
  have hScale : Continuous (fun z : UnitSphere 3 => R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  exact ((continuous_const.mul (hScale.inner continuous_const)).div_const _).mul (hu.comp hScale)

private theorem integral_reflectedNormalWeight_eq_one {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0) :
    (∫ z in upperHemisphere n, reflectedNormalWeight R n u z ∂unitSphereProbability 3) = 1 := by
  have h0 := hasDerivAt_oddHalfBallData_normal hR hn hu hu0 hZero hC hLap
    (x := 0) (by simp) (mem_ball_self hR)
  have h0' := h0.unique (show HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (0 + t • n)) 1 0 by
    simpa only [zero_add] using hNormalize)
  simpa only [smul_zero, platePoissonNormalKernel_zero, mul_one] using h0'

theorem reflectedBallPoissonIntegral_height_bounds {R r : ℝ}
    (hR : 0 < R) {n y : Ambient 3} (hn : ‖n‖ = 1) (hy : ‖y‖ / R ≤ r) (hr : r < 1)
    (hHeight : 0 < plateHeight n y) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) :
    ((1 - r) / (1 + r) ^ 4) *
      (∫ z in upperHemisphere n, reflectedNormalWeight R n u z ∂unitSphereProbability 3) ≤
      reflectedBallPoissonIntegral R n u y / plateHeight n y ∧
    reflectedBallPoissonIntegral R n u y / plateHeight n y ≤
      ((1 + r) / (1 - r) ^ 4) *
        (∫ z in upperHemisphere n, reflectedNormalWeight R n u z ∂unitSphereProbability 3) := by
  let μ := (unitSphereProbability 3).restrict (upperHemisphere n)
  let ξ (z : UnitSphere 3) : Ambient 3 := R • (z : Ambient 3)
  let K (z : UnitSphere 3) : ℝ :=
    (ballPoissonKernel R y (ξ z) - ballPoissonKernel R y (reflectPole n (ξ z))) *
      u (ξ z) / plateHeight n y
  let w := reflectedNormalWeight R n u
  let lo := (1 - r) / (1 + r) ^ 4
  let hi := (1 + r) / (1 - r) ^ 4
  change lo * (∫ z, w z ∂μ) ≤ _ ∧ _ ≤ hi * (∫ z, w z ∂μ)
  have hK : ∫ z, K z ∂μ = reflectedBallPoissonIntegral R n u y / plateHeight n y :=
    integral_div _ _
  rw [← hK, ← integral_const_mul, ← integral_const_mul]
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hScale : Continuous ξ := continuous_subtype_val.const_smul R
  have hy' : y ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    simpa using (div_lt_iff₀ hR).mp (hy.trans_lt hr)
  have hK₀ : Continuous (fun z : UnitSphere 3 => ballPoissonKernel R y (ξ z)) :=
    continuous_ballPoissonKernel_scale hR hy'
  have hK₁ : Continuous (fun z : UnitSphere 3 => ballPoissonKernel R y (reflectPole n (ξ z))) := by
    have heq (z : UnitSphere 3) : reflectPole n (ξ z) = ξ (spherePlateReflection n z) := by
      rw [← plateReflection_eq_reflectPole hn]
      exact (plateReflection n).map_smul R (z : Ambient 3)
    simp_rw [heq]
    exact hK₀.comp (spherePlateReflection n).continuous
  have hKi : Integrable K μ := (((hK₀.sub hK₁).mul
    (hu.comp hScale)).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWi : Integrable w μ :=
    (continuous_reflectedNormalWeight R n hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : ∀ᵐ z ∂μ, lo * w z ≤ K z ∧ K z ≤ hi * w z := by
    filter_upwards [ae_restrict_mem (measurableSet_upperHemisphere n)] with z hz
    have hzPos : 0 < ⟪(z : Ambient 3), n⟫_ℝ := hz
    have hξ : ‖ξ z‖ = R := by
      dsimp [ξ]
      rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 z.property, mul_one]
    have hξn : 0 ≤ ⟪ξ z, n⟫_ℝ := by
      dsimp [ξ]
      rw [real_inner_smul_left]
      exact mul_nonneg hR.le hzPos.le
    have H := reflectedKernel_div_height_bounds hR hn hξ
      (show 0 < ⟪y, n⟫_ℝ by simpa using hHeight) hξn hy hr
    have Hl := mul_le_mul_of_nonneg_right H.1 (hu0 (ξ z))
    have Hr := mul_le_mul_of_nonneg_right H.2 (hu0 (ξ z))
    dsimp only [w, K, reflectedNormalWeight, lo, hi, ξ] at Hl Hr ⊢
    simp only [plateHeight_apply]
    constructor
    · convert Hl using 1 <;> ring
    · convert Hr using 1 <;> ring
  exact ⟨integral_mono_ae (hWi.const_mul lo) hKi (ha.mono fun _ hz => hz.1),
    integral_mono_ae hKi (hWi.const_mul hi) (ha.mono fun _ hz => hz.2)⟩

private theorem integral_reflectedNormalWeight_one_le {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) :
    (∫ z in upperHemisphere n, reflectedNormalWeight R n (fun _ => 1) z
      ∂unitSphereProbability 3) ≤ 6 / R := by
  let μ := (unitSphereProbability 3).restrict (upperHemisphere n)
  let w := reflectedNormalWeight R n (fun _ => 1)
  let := unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hWi : Integrable w μ :=
    (continuous_reflectedNormalWeight R n continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : ∀ z, w z ≤ 6 / R := by
    intro z
    have hInner : ⟪R • (z : Ambient 3), n⟫_ℝ ≤ R := by
      calc
        _ ≤ ‖R • (z : Ambient 3)‖ * ‖n‖ := real_inner_le_norm _ _
        _ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le,
          mem_sphere_zero_iff_norm.1 z.property, hn, mul_one, mul_one]
    unfold w reflectedNormalWeight
    rw [mul_one]
    calc
      _ ≤ 6 * R / R ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInner (by positivity))
        (sq_nonneg _)
      _ = 6 / R := by field_simp
  calc
    (∫ z, w z ∂μ) ≤ ∫ _z : UnitSphere 3, (6 / R) ∂μ :=
      integral_mono hWi (integrable_const _) hw
    _ = μ.real univ * (6 / R) := by rw [integral_const, smul_eq_mul]
    _ ≤ 6 / R := by
      have hm : μ.real univ ≤ 1 := by
        rw [measureReal_def, ← ENNReal.toReal_one]
        apply ENNReal.toReal_mono ENNReal.one_ne_top
        change (unitSphereProbability 3).restrict (upperHemisphere n) univ ≤ 1
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (subset_univ _)).trans (by simp)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hR.le)


/-- For a centrally normalized flat-zero half-ball profile the height quotient has the paper's
two-sided radial bounds. -/
theorem halfBallProfile_div_height_bounds {R r : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0)
    {y : Ambient 3} (hy : ‖y‖ / R ≤ r) (hr : r < 1) (hh : 0 < plateHeight n y) :
    (1 - r) / (1 + r) ^ 4 ≤ u y / plateHeight n y ∧
      u y / plateHeight n y ≤ (1 + r) / (1 - r) ^ 4 := by
  have hy' : y ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    simpa using (div_lt_iff₀ hR).mp (hy.trans_lt hr)
  have hRep := oddHalfBallData_eq_reflectedBallPoissonIntegral hR hn hu hu0 hZero hC hLap hy'
  rw [oddHalfBallData, ite_eq_left hh.le] at hRep
  rw [hRep]
  have h := reflectedBallPoissonIntegral_height_bounds hR hn hy hr hh hu hu0
  rw [integral_reflectedNormalWeight_eq_one hR hn hu hu0 hZero hC hLap hNormalize, mul_one, mul_one] at h
  exact h

/-- The old profile on the fluid part of the comparison cap is at most two. -/
theorem halfBallProfile_le_two_at_39_100 {n : Ambient 3} (hn : ‖n‖ = 1)
    {u : Ambient 3 → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0)
    {y : Ambient 3} (hy : ‖y‖ ≤ 39 / 100) (hh : 0 ≤ plateHeight n y)
    (hh' : plateHeight n y ≤ 1 / 32) : u y ≤ 2 := by
  rcases hh.eq_or_lt with hz | hpos
  · rw [hZero y hz.symm]
    norm_num
  have hy' : ‖y‖ / (74 / 100 : ℝ) ≤ 39 / 74 := (div_le_iff₀ (by norm_num)).2 (by
    norm_num at hy ⊢
    exact hy)
  have h := (halfBallProfile_div_height_bounds (by norm_num) hn hu hu0 hZero hC hLap
    hNormalize hy' (by norm_num) hpos).2
  calc
    u y ≤ ((1 + (39 / 74 : ℝ)) / (1 - 39 / 74) ^ 4) * plateHeight n y :=
      (div_le_iff₀ hpos).mp h
    _ ≤ ((1 + (39 / 74 : ℝ)) / (1 - 39 / 74) ^ 4) * (1 / 32) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ ≤ 2 := by norm_num

/-- The actual Brownian cap probability for an axial pole of height at most half the radius. -/
theorem harmonicMeasure_halfBall_cap_axis_le {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hhR : h ≤ R / 2) {n : Ambient 3} (hn : ‖n‖ = 1) :
    (harmonicMeasure (ball 0 R ∩ {x | 0 < plateHeight n x}) (h • n)).real
      (sphere 0 R ∩ {x | 0 < plateHeight n x}) ≤ 32 * h / R := by
  let A : Set (Ambient 3) := {x | 0 < plateHeight n x}
  let D := ball (0 : Ambient 3) R ∩ A
  let cap := sphere (0 : Ambient 3) R ∩ A
  have hNorm : ‖h • n‖ = h := by rw [norm_smul, hn, Real.norm_of_nonneg hh.le, mul_one]
  have hHeight : plateHeight n (h • n) = h := by
    rw [plateHeight_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hp : h • n ∈ D := ⟨by
    rw [mem_ball, dist_zero_right, hNorm]
    linarith, by change 0 < plateHeight n (h • n); rwa [hHeight]⟩
  by_cases hSmall : h / R ≤ 1 / 32
  · have hpSmall : ‖h • n‖ / R ≤ 1 / 32 := by rwa [hNorm]
    have hBound := (reflectedBallPoissonIntegral_height_bounds hR hn hpSmall
      (by norm_num) (show 0 < plateHeight n (h • n) by rwa [hHeight])
        (u := fun _ => 1) continuous_const (fun _ => zero_le_one)).2
    rw [hHeight] at hBound
    have hMass := integral_reflectedNormalWeight_one_le hR hn
    have hRat : reflectedBallPoissonIntegral R n (fun _ => 1) (h • n) / h ≤ 32 / R := by
      calc
        _ ≤ ((1 + (1 / 32 : ℝ)) / (1 - 1 / 32) ^ 4) *
            (∫ z in upperHemisphere n, reflectedNormalWeight R n (fun _ => 1) z
              ∂unitSphereProbability 3) := hBound
        _ ≤ ((1 + (1 / 32 : ℝ)) / (1 - 1 / 32) ^ 4) * (6 / R) :=
          mul_le_mul_of_nonneg_left hMass (by positivity)
        _ ≤ 32 / R := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hR.le
    rw [harmonicMeasure_halfBall_cap_eq_reflected hR hn hp]
    calc
      _ ≤ (32 / R) * h := (div_le_iff₀ hh).mp hRat
      _ = _ := by ring
  · let μ := harmonicMeasure D (h • n)
    let : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) _
      (isOpen_ball.inter (isOpen_lt continuous_const (plateHeight n).continuous))
      (isBounded_ball.subset inter_subset_left)
    have hOne : μ.real cap ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans (by simp))
    change μ.real cap ≤ _
    apply hOne.trans
    rw [mul_div_assoc]
    linarith [lt_of_not_ge hSmall]


/-- The odd old profile has absolute value below 256 on the radius-0.533 ball. -/
theorem norm_oddHalfBallData_lt_256_at_533_1000 {n : Ambient 3} (hn : ‖n‖ = 1)
    {u : Ambient 3 → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0)
    {y : Ambient 3} (hy : ‖y‖ ≤ 533 / 1000) :
    ‖oddHalfBallData (plateReflection n) (plateHeight n) u y‖ < 256 := by
  have hUpper (p : Ambient 3) (hp : ‖p‖ ≤ 533 / 1000) (hh : 0 ≤ plateHeight n p) :
      u p < 256 := by
    rcases hh.eq_or_lt with hz | hpos
    · rw [hZero p hz.symm]
      norm_num
    have hRatio : ‖p‖ / (74 / 100 : ℝ) ≤ 533 / 740 := (div_le_iff₀ (by norm_num)).2 (by
      norm_num at hp ⊢
      exact hp)
    have h := (halfBallProfile_div_height_bounds (by norm_num) hn hu hu0 hZero hC hLap
      hNormalize hRatio (by norm_num) hpos).2
    have hHeight : plateHeight n p ≤ 533 / 1000 := by
      rw [plateHeight_apply]
      calc
        _ ≤ ‖p‖ * ‖n‖ := real_inner_le_norm _ _
        _ ≤ _ := by simpa only [hn, mul_one] using hp
    calc
      u p ≤ ((1 + (533 / 740 : ℝ)) / (1 - 533 / 740) ^ 4) * plateHeight n p :=
        (div_le_iff₀ hpos).mp h
      _ ≤ ((1 + (533 / 740 : ℝ)) / (1 - 533 / 740) ^ 4) * (533 / 1000) :=
        mul_le_mul_of_nonneg_left hHeight (by positivity)
      _ < 256 := by norm_num
  by_cases hh : 0 ≤ plateHeight n y
  · rw [oddHalfBallData, ite_eq_left hh, Real.norm_of_nonneg (hu0 y)]
    exact hUpper y hy hh
  · rw [oddHalfBallData, ite_eq_right hh, norm_neg, Real.norm_of_nonneg (hu0 _)]
    exact hUpper _ (by simpa only [(plateReflection n).norm_map] using hy)
      (by rw [plateHeight_reflection hn]; exact neg_nonneg.mpr (le_of_not_ge hh))


private theorem harmonicMeasure_translate_sub_preimage_apply
    (c p : Ambient 3) {D S : Set (Ambient 3)} (hD : IsOpen D) (hS : MeasurableSet S) :
    harmonicMeasure ((fun x => x - c) ⁻¹' D) (c + p) ((fun x => x - c) ⁻¹' S) =
      harmonicMeasure D p S := by
  let f : Ambient 3 → Ambient 3 := fun x => x - c
  have hf : Continuous f := continuous_id.sub continuous_const
  have hD' : IsOpen (f ⁻¹' D) := hD.preimage hf
  have hS' : MeasurableSet (f ⁻¹' S) := hS.preimage hf.measurable
  have hT : Measurable (translatePath c) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hClock (γ : Path (Ambient 3)) : exitTime (f ⁻¹' D) (translatePath c γ) = exitTime D γ := by
    have hOutside : outsideTimes (f ⁻¹' D) (translatePath c γ) = outsideTimes D γ := by
      ext t
      simp [outsideTimes, f, add_comm c]
    unfold exitTime
    rw [hOutside]
  have hPoint (γ : Path (Ambient 3)) :
      f (exitPoint (f ⁻¹' D) (translatePath c γ)) = exitPoint D γ := by
    unfold exitPoint
    rw [hClock]
    simp [f, add_comm c]
  rw [harmonicMeasure_apply_eq_exitEvent (c + p) hD' hS',
    harmonicMeasure_apply_eq_exitEvent p hD hS, ← map_translatePath_euclideanWiener_add c p,
    Measure.map_apply hT (measurableSet_exitEvent hD' hS')]
  congr 1
  ext γ
  change (exitTime (f ⁻¹' D) (translatePath c γ) ≠ ⊤ ∧
    f (exitPoint (f ⁻¹' D) (translatePath c γ)) ∈ S) ↔
      (exitTime D γ ≠ ⊤ ∧ exitPoint D γ ∈ S)
  rw [hClock, hPoint]

/-- The axial cap bound at a translated half-ball center in physical coordinates. -/
theorem harmonicMeasure_translatedHalfBall_cap_axis_le (c : Ambient 3)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R / 2) {n : Ambient 3}
    (hn : ‖n‖ = 1) :
    (harmonicMeasure (ball c R ∩ {x | 0 < plateHeight n (x - c)}) (c + h • n)).real
      (sphere c R ∩ {x | 0 < plateHeight n (x - c)}) ≤ 32 * h / R := by
  let A : Set (Ambient 3) := {x | 0 < plateHeight n x}
  have hA : IsOpen A := isOpen_lt continuous_const (plateHeight n).continuous
  have hD : IsOpen (ball (0 : Ambient 3) R ∩ A) := isOpen_ball.inter hA
  have hS : MeasurableSet (sphere (0 : Ambient 3) R ∩ A) :=
    isClosed_sphere.measurableSet.inter hA.measurableSet
  have hd : (fun x => x - c) ⁻¹' (ball (0 : Ambient 3) R ∩ A) =
      ball c R ∩ {x | 0 < plateHeight n (x - c)} := by
    ext x
    simp [A, mem_ball, dist_eq_norm]
  have hs : (fun x => x - c) ⁻¹' (sphere (0 : Ambient 3) R ∩ A) =
      sphere c R ∩ {x | 0 < plateHeight n (x - c)} := by
    ext x
    simp [A]
  have he := harmonicMeasure_translate_sub_preimage_apply c (h • n) hD hS
  rw [hd, hs] at he
  simp only [measureReal_def, he]
  exact harmonicMeasure_halfBall_cap_axis_le hR hh hhR hn


/-- The odd extension is smooth and harmonic throughout the full ball, including the plate. -/
theorem harmonicOnNhd_contDiffOn_oddHalfBallData {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0) :
    InnerProductSpace.HarmonicOnNhd (oddHalfBallData (plateReflection n) (plateHeight n) u)
      (ball 0 R) ∧ ContDiffOn ℝ ∞ (oddHalfBallData (plateReflection n) (plateHeight n) u)
        (ball 0 R) := by
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  let f := (sphere (0 : Ambient 3) R).indicator g
  have hg : Continuous g := continuous_oddHalfBallData (plateReflection_eq_self hn) hu hZero
  have hf : Measurable f := hg.measurable.indicator isClosed_sphere.measurableSet
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Ambient 3) R).exists_bound_of_continuousOn hg.continuousOn
  have hBound (x : Ambient 3) : ‖f x‖ ≤ max M 0 := by
    by_cases hx : x ∈ sphere (0 : Ambient 3) R
    · rw [show f x = g x from indicator_of_mem hx _]
      exact (hM x hx).trans (le_max_left _ _)
    · simp [f, indicator_of_notMem hx]
  have hFin : ∀ x ∈ ball (0 : Ambient 3) R,
      ∀ᵐ γ ∂euclideanWiener 3 x, exitTime (ball 0 R) γ ≠ ⊤ :=
    fun x _ => euclideanWiener_ae_finiteExit (by decide) x isBounded_ball
  have hEq : EqOn g (exitPotential (ball 0 R) f) (ball 0 R) := by
    intro x hx
    calc
      g x = reflectedBallPoissonIntegral R n u x :=
        oddHalfBallData_eq_reflectedBallPoissonIntegral hR hn hu hu0 hZero hC hLap hx
      _ = ∫ y, g y ∂harmonicMeasure (ball 0 R) x := by
        rw [integral_harmonicMeasure_ball_eq_ballPoissonIntegral hR hx hg,
          ballPoissonIntegral_oddHalfBallData_eq_reflected hR hn hu hZero hx]
      _ = exitPotential (ball 0 R) f x := by
        apply integral_congr_ae
        filter_upwards [ae_iff.2 (harmonicMeasure_frontier_compl isOpen_ball hx)] with y hy
        rw [frontier_ball _ hR.ne'] at hy
        exact (indicator_of_mem hy _).symm
  have hH := harmonicOnNhd_exitPotential (by decide) isOpen_ball hFin hf hBound
  have hSmooth := contDiffOn_exitPotential (by decide) isOpen_ball hFin hf hBound
  refine ⟨?_, hSmooth.congr hEq⟩
  intro x hx
  have hNear : g =ᶠ[𝓝 x] exitPotential (ball 0 R) f :=
    (show ∀ᶠ y in 𝓝 x, y ∈ ball 0 R from isOpen_ball.mem_nhds hx).mono hEq
  exact (InnerProductSpace.harmonicAt_congr_nhds hNear).2 (hH x hx)


private theorem iteratedFDeriv_affine_smul (g : Ambient 3 → ℝ) (c : Ambient 3)
    {s : ℝ} (hs : s ≠ 0) (k : ℕ) (x : Ambient 3) :
    iteratedFDeriv ℝ k (fun y : Ambient 3 => g (c + s • y)) x =
      s ^ k • iteratedFDeriv ℝ k g (c + s • x) := by
  let e : Ambient 3 ≃L[ℝ] Ambient 3 :=
    (LinearEquiv.smulOfNeZero ℝ (Ambient 3) s hs).toContinuousLinearEquiv
  have he (z : Ambient 3) : e z = s • z := rfl
  have h := e.iteratedFDerivWithin_comp_right (s := (univ : Set (Ambient 3)))
    (fun y => g (c + y)) uniqueDiffOn_univ (x := x) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  rw [show (fun y : Ambient 3 => g (c + s • y)) = (fun y => g (c + y)) ∘ e
    from funext fun y => by simp [he], h, iteratedFDeriv_comp_add_left]
  ext v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
  simp only [ContinuousLinearEquiv.coe_coe, he]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Transfer the center Poisson bound to the old odd profile on radius 0.47. -/
theorem norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 {n : Ambient 3}
    (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0)
    {c : Ambient 3} (hc : ‖c‖ ≤ 47 / 100) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (oddHalfBallData (plateReflection n) (plateHeight n) u) c‖ ≤
      168 * 256 * 16 ^ k := by
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  let s : ℝ := 1 / 16
  let A : Ambient 3 → Ambient 3 := fun z => c + s • z
  let f := g ∘ A
  have hs : 0 < s := by norm_num [s]
  have hNorm (z : Ambient 3) : ‖A z‖ ≤ ‖c‖ + s * ‖z‖ := by
    simpa [A, norm_smul, Real.norm_of_nonneg hs.le] using norm_add_le c (s • z)
  have hA2 : MapsTo A (ball 0 2) (ball 0 (74 / 100)) := by
    intro z hz
    have hzn : ‖z‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hz
    rw [mem_ball, dist_zero_right]
    exact (hNorm z).trans_lt (by dsimp [s]; linarith)
  have hAc : ContDiff ℝ 3 A := by
    change ContDiff ℝ 3 (fun z : Ambient 3 => c + s • z)
    exact contDiff_const.add (contDiff_id.const_smul s)
  have hgc : Continuous g := continuous_oddHalfBallData (fun x hx => by
    have hx' : ⟪x, n⟫_ℝ = 0 := by simpa using hx
    simp [plateReflection_apply hn, hx']) hu hZero
  have hf : Continuous f := hgc.comp hAc.continuous
  have hReg := harmonicOnNhd_contDiffOn_oddHalfBallData (by norm_num) hn hu hu0 hZero hC hLap
  have hfC : ContDiffOn ℝ 3 f (ball 0 2) :=
    (hReg.2.of_le (by simp)).comp hAc.contDiffOn hA2
  have hfLap (x : Ambient 3) (hx : x ∈ ball 0 2) : (Δ f) x = 0 := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hgLap : (Δ g) (A x) = 0 := (hReg.1 (A x) (hA2 hx)).2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b] at hgLap ⊢
    change (∑ i, iteratedFDeriv ℝ 2 (fun y : Ambient 3 => g (c + s • y)) x ![b i, b i]) = 0
    simp only [iteratedFDeriv_affine_smul g c hs.ne', smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    change (∑ i, iteratedFDeriv ℝ 2 g (A x) ![b i, b i]) = 0 at hgLap
    rw [show c + s • x = A x by rfl, hgLap, mul_zero]
  have hCl : closure (ball (0 : Ambient 3) 1) ⊆ ball 0 2 :=
    fun _ hy => mem_ball.2 ((mem_closedBall.1 (closure_ball_subset_closedBall hy)).trans_lt (by norm_num))
  have hEqOn : EqOn f (ballPoissonIntegral 1 f) (ball 0 1) := by
    intro x hx
    have hl (x' : Ambient 3) (hx' : x' ∈ ball 0 1) : (Δ f) x' = 0 :=
      hfLap x' ((subset_closure.trans hCl) hx')
    have hUp := integral_harmonicMeasure_le_of_laplacian_nonpos (by decide : 0 < 3)
      x isOpen_ball isBounded_ball hx isOpen_ball hCl hfC (fun y hy => (hl y hy).le)
    have hDown := integral_harmonicMeasure_le_of_laplacian_nonpos (by decide : 0 < 3)
      x isOpen_ball isBounded_ball hx isOpen_ball hCl hfC.neg (fun y hy => by
        change (Δ (-f)) y ≤ 0
        rw [InnerProductSpace.laplacian_neg]
        change -(Δ f) y ≤ 0
        rw [hl y hy, neg_zero])
    change (∫ y, -f y ∂harmonicMeasure (ball 0 1) x) ≤ -f x at hDown
    rw [integral_neg] at hDown
    exact (le_antisymm hUp (neg_le_neg_iff.mp hDown)).symm.trans
      (integral_harmonicMeasure_ball_eq_ballPoissonIntegral zero_lt_one hx hf)
  have hBound (z : Ambient 3) (hz : z ∈ sphere 0 1) : ‖f z‖ ≤ 256 := by
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hRadius : ‖A z‖ ≤ 533 / 1000 := (hNorm z).trans (by rw [hzn]; dsimp [s]; linarith)
    exact (norm_oddHalfBallData_lt_256_at_533_1000 hn hu hu0 hZero hC hLap hNormalize hRadius).le
  have hEv : f =ᶠ[𝓝 0] ballPoissonIntegral 1 f :=
    (show ∀ᶠ y in 𝓝 (0 : Ambient 3), y ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one).mono hEqOn
  have hD : ‖iteratedFDeriv ℝ k f 0‖ ≤ 168 * 256 := by
    rw [(hEv.iteratedFDeriv ℝ k).eq_of_nhds]
    exact norm_iteratedFDeriv_ballPoissonIntegral_one_zero_le k hf
      (fun z => norm_iteratedFDeriv_ballPoissonKernel_center_le
        (mem_sphere_zero_iff_norm.mp z.property) hk)
      (fun z => hBound z z.property)
  change ‖iteratedFDeriv ℝ k (fun y : Ambient 3 => g (c + s • y)) 0‖ ≤ _ at hD
  rw [iteratedFDeriv_affine_smul g c hs.ne', smul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hs.le k)] at hD
  have hh : ‖iteratedFDeriv ℝ k g c‖ ≤ (168 * 256) / s ^ k :=
    (le_div_iff₀ (pow_pos hs k)).2 ((mul_comm _ _).trans_le hD)
  change ‖iteratedFDeriv ℝ k g c‖ ≤ _
  calc
    _ ≤ (168 * 256) / s ^ k := hh
    _ = _ := by
      dsimp only [s]
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num


/-- The old inward normal slope satisfies the paper's two plate bounds. -/
theorem oddHalfBallData_normal_bounds_at_47_100_and_355_1000 {n : Ambient 3}
    (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0) :
    (∀ x : Ambient 3, ‖x‖ ≤ 47 / 100 → plateHeight n x = 0 →
      deriv (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (x + t • n)) 0 ≤ 128) ∧
    (∀ x : Ambient 3, ‖x‖ ≤ 355 / 1000 → plateHeight n x = 0 →
      1 / 16 ≤ deriv
        (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (x + t • n)) 0) := by
  let R : ℝ := 74 / 100
  have hR : 0 < R := by norm_num [R]
  obtain ⟨hProb, hD⟩ := oddHalfBallData_normal_probability_average hR hn hu hu0 hZero hC hLap hNormalize
  let := hProb
  have hScale (x : Ambient 3) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_inv_mul]
  constructor
  · intro x hx hPlate
    have hxR : x ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      exact hx.trans_lt (by norm_num [R])
    rw [(hD x hxR hPlate).deriv]
    apply integral_platePoissonNormalKernel_le_128 hR hn
    rw [hScale]
    apply (div_le_iff₀ hR).2
    norm_num [R] at hx ⊢
    exact hx
  · intro x hx hPlate
    have hxR : x ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      exact hx.trans_lt (by norm_num [R])
    rw [(hD x hxR hPlate).deriv]
    apply one_div_sixteen_le_integral_platePoissonNormalKernel hR hn
    rw [hScale]
    apply (div_le_iff₀ hR).2
    norm_num [R] at hx ⊢
    exact hx


/-- The horizontal Hessian of a restricted normal derivative contracts the ambient third
differential with two tangent vectors and the normal. -/
theorem iteratedFDeriv_two_plate_normal_derivative {g : Ambient 3 → ℝ}
    (A : Ambient 2 →ₗᵢ[ℝ] Ambient 3) (n : Ambient 3) (x u : Ambient 2)
    (hg : ContDiffAt ℝ 3 g (A x)) :
    iteratedFDeriv ℝ 2 (fun z : Ambient 2 => fderiv ℝ g (A z) n) x ![u, u] =
      iteratedFDeriv ℝ 3 g (A x) (Fin.snoc ![A u, A u] n) := by
  let G := fderiv ℝ g
  let L := A.toContinuousLinearMap
  let eval := ContinuousLinearMap.apply ℝ ℝ n
  have hG : ContDiffAt ℝ 2 G (L x) := hg.fderiv_right (m := 2) (by norm_num)
  have hGcomp : ContDiffAt ℝ 2 (G ∘ L) x := hG.comp x L.contDiff.contDiffAt
  have hcomp : iteratedFDeriv ℝ 2 (G ∘ L) x =
      (iteratedFDeriv ℝ 2 G (L x)).compContinuousLinearMap (fun _ => L) := by
    obtain ⟨s, hs, hsG⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U, hUs, hU, hxU⟩ := _root_.mem_nhds_iff.mp hs
    have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
    have h := L.iteratedFDerivWithin_comp_right (hsG.mono hUs) hU.uniqueDiffOn
      hpre.uniqueDiffOn hxU (i := 2) le_rfl
    rw [iteratedFDerivWithin_of_isOpen 2 hpre (show x ∈ L ⁻¹' U from hxU),
      iteratedFDerivWithin_of_isOpen 2 hU hxU] at h
    exact h
  change iteratedFDeriv ℝ 2 (eval ∘ (G ∘ L)) x ![u, u] = _
  rw [eval.iteratedFDeriv_comp_left hGcomp (i := 2) le_rfl, hcomp]
  have hu : (fun i : Fin 2 => L (![u, u] i)) = ![A u, A u] := by
    funext i
    fin_cases i <;> rfl
  have hsnoc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 2) (f := g) (x := A x)
    (Fin.snoc ![A u, A u] n)
  rw [Fin.init_snoc, Fin.snoc_last] at hsnoc
  change (iteratedFDeriv ℝ 2 G (A x) (fun i => L (![u, u] i))) n = _
  rw [hu]
  exact hsnoc.symm

/-- The Laplacian of the plate restriction of a unit normal derivative has magnitude at most
twice the ambient third-derivative tensor norm bound. -/
theorem abs_laplacian_plate_normal_derivative_le {g : Ambient 3 → ℝ}
    (A : Ambient 2 →ₗᵢ[ℝ] Ambient 3) {n : Ambient 3} (hn : ‖n‖ = 1) (x : Ambient 2)
    (hg : ContDiffAt ℝ 3 g (A x)) {B : ℝ} (hB : ‖iteratedFDeriv ℝ 3 g (A x)‖ ≤ B) :
    |(Δ (fun z : Ambient 2 => fderiv ℝ g (A z) n)) x| ≤ 2 * B := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdiag (i : Fin 2) :
      ‖iteratedFDeriv ℝ 2 (fun z : Ambient 2 => fderiv ℝ g (A z) n) x ![e i, e i]‖ ≤ B := by
    rw [iteratedFDeriv_two_plate_normal_derivative A n x (e i) hg]
    have hterm := (iteratedFDeriv ℝ 3 g (A x)).le_opNorm (Fin.snoc ![A (e i), A (e i)] n)
    have he : ‖e i‖ = 1 := e.norm_eq_one i
    have hprod : ∏ j, ‖(Fin.snoc ![A (e i), A (e i)] n : Fin 3 → Ambient 3) j‖ = 1 := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.prod_univ_two, A.norm_map, he, hn]
    rw [hprod, mul_one] at hterm
    exact hterm.trans hB
  rw [← Real.norm_eq_abs, laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (by linarith [hdiag 0, hdiag 1])


private theorem deriv_affine_line_eq_fderiv {g : Ambient 3 → ℝ} {x : Ambient 3}
    (hg : DifferentiableAt ℝ g x) (n : Ambient 3) :
    deriv (fun t : ℝ => g (x + t • n)) 0 = fderiv ℝ g x n := by
  have hLine : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
  have hD : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • n) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact (hD.comp_hasDerivAt 0 hLine).deriv

/-- On the comparison plate, the horizontal Laplacian of the old normal slope is at most
the bound used in the physical comparison. -/
theorem abs_laplacian_oddHalfBallData_normal_le_at_47_100
    (A : Ambient 2 →ₗᵢ[ℝ] Ambient 3) {n : Ambient 3}
    (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (74 / 100) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0)
    {x : Ambient 2} (hx : ‖A x‖ ≤ 47 / 100) :
    |(Δ (fun z : Ambient 2 => deriv (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (A z + t • n)) 0)) x| ≤
        (2 : ℝ) ^ 31 := by
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  have hx' : A x ∈ ball 0 (74 / 100) := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_lt (by norm_num)
  have hg := (harmonicOnNhd_contDiffOn_oddHalfBallData (by norm_num) hn hu hu0 hZero hC hLap).2
  have hg' : ContDiffOn ℝ 3 g (ball 0 (74 / 100)) := hg.of_le (by simp)
  have hg₃ (z : Ambient 2) (hz : A z ∈ ball 0 (74 / 100)) : ContDiffAt ℝ 3 g (A z) :=
    hg'.contDiffAt (isOpen_ball.mem_nhds hz)
  have hNear : (fun z : Ambient 2 => deriv (fun t : ℝ => g (A z + t • n)) 0) =ᶠ[𝓝 x]
      (fun z : Ambient 2 => fderiv ℝ g (A z) n) :=
    (show ∀ᶠ z in 𝓝 x, A z ∈ ball 0 (74 / 100) from
      A.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx')).mono
      (fun z hz => deriv_affine_line_eq_fderiv ((hg₃ z hz).differentiableAt (by norm_num)) n)
  change |(Δ (fun z : Ambient 2 => deriv (fun t : ℝ => g (A z + t • n)) 0)) x| ≤ _
  rw [(laplacian_congr_nhds hNear).eq_of_nhds]
  have hB := norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 hn hu hu0 hZero hC hLap hNormalize hx
    (k := 3) le_rfl
  exact (abs_laplacian_plate_normal_derivative_le A hn x (hg₃ x hx') hB).trans (by norm_num)

end

end ABG4.ReflectedKernel
