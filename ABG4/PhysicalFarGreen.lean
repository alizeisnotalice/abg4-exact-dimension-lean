module

public import Harmonic.GreenOccupation3
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Half-ball image estimate at the physical site

Exterior Newtonian averaging identifies the method-of-images expression
with the actual Brownian Green potential. The image expression gives
the quantitative lower bound used in the far Green comparison.
-/

@[expose] public section

namespace ABG4.PhysicalFarGreen
open Harmonic EuclideanGeometry Filter MeasureTheory Set

noncomputable section

/-- The axial pole with third coordinate `c`. -/
def pole (c : ℝ) : Ambient 3 := PiLp.single 2 (2 : Fin 3) c

private theorem norm_pole (c : ℝ) : ‖pole c‖ = |c| := by
  rw [pole, PiLp.norm_single, Real.norm_eq_abs]

private theorem dist_pole_upper (x : Ambient 3) (c : ℝ) :
    dist x (pole c) ≤ ‖x‖ + |c| := by
  simpa only [dist_zero_right, dist_zero_left, norm_pole] using
    dist_triangle x (0 : Ambient 3) (pole c)

private theorem dist_pole_lower (x : Ambient 3) (c : ℝ) :
    |c| - ‖x‖ ≤ dist x (pole c) := by
  apply sub_le_iff_le_add.mpr
  simpa only [dist_zero_left, norm_pole, add_comm] using
    dist_triangle (0 : Ambient 3) x (pole c)

private theorem dist_pole_lower' (x : Ambient 3) (c : ℝ) :
    ‖x‖ - |c| ≤ dist x (pole c) := by
  apply sub_le_iff_le_add.mpr
  simpa only [dist_zero_right, norm_pole] using
    dist_triangle x (pole c) (0 : Ambient 3)

private theorem dist_pole_sq_diff (x : Ambient 3) (c : ℝ) :
    dist x (pole (-c)) ^ 2 - dist x (pole c) ^ 2 = 4 * c * x (2 : Fin 3) := by
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [pole, PiLp.single_apply]
  ring

private theorem reciprocal_diff {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ^ 2 - a ^ 2 = 4 * c * z) :
    a⁻¹ - b⁻¹ = (4 * c * z) / (a * b * (a + b)) := by
  calc
    a⁻¹ - b⁻¹ = (b ^ 2 - a ^ 2) / (a * b * (a + b)) := by
      field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
      ring
    _ = _ := by rw [h]

/-- Unnormalized difference from a pole and its reflection. -/
def polePair (x : Ambient 3) (c : ℝ) : ℝ :=
  (dist x (pole c))⁻¹ - (dist x (pole (-c)))⁻¹

/-- The method-of-images expression for the half-ball with pole height `1/8`. -/
def imageKernel (x : Ambient 3) : ℝ :=
  (polePair x (1 / 8) - ((73 / 100) / (1 / 8)) *
    polePair x ((73 / 100) ^ 2 / (1 / 8))) / (4 * Real.pi)

private theorem polePair_near_lower (x : Ambient 3) (hx : ‖x‖ = 42 / 100)
    (hz : 0 ≤ x (2 : Fin 3)) :
    (3 / 2) * x (2 : Fin 3) ≤ polePair x (1 / 8) := by
  let a := dist x (pole (1 / 8))
  let b := dist x (pole (-(1 / 8)))
  have ha : 0 < a := by
    have h := dist_pole_lower' x (1 / 8)
    norm_num [hx] at h
    exact (by norm_num : (0 : ℝ) < 59 / 200).trans_le h
  have hb : 0 < b := by
    have h := dist_pole_lower' x (-(1 / 8))
    norm_num [hx] at h
    exact (by norm_num : (0 : ℝ) < 59 / 200).trans_le h
  have ha' : a ≤ 109 / 200 := by
    have h := dist_pole_upper x (1 / 8)
    norm_num [a, hx] at h ⊢
    exact h
  have hb' : b ≤ 109 / 200 := by
    have h := dist_pole_upper x (-(1 / 8))
    norm_num [b, hx] at h ⊢
    exact h
  have hd : a * b * (a + b) ≤ (109 / 200) * (109 / 200) * ((109 / 200) + (109 / 200)) :=
    mul_le_mul (mul_le_mul ha' hb' hb.le (by norm_num)) (add_le_add ha' hb')
      (add_nonneg ha.le hb.le) (by norm_num)
  change _ ≤ a⁻¹ - b⁻¹
  rw [reciprocal_diff ha hb (dist_pole_sq_diff x (1 / 8))]
  calc
    _ ≤ (4 * (1 / 8) * x (2 : Fin 3)) /
        ((109 / 200) * (109 / 200) * ((109 / 200) + (109 / 200))) := by
      norm_num
      linarith
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd

private theorem polePair_image_upper (x : Ambient 3) (hx : ‖x‖ = 42 / 100)
    (hz : 0 ≤ x (2 : Fin 3)) :
    ((73 / 100) / (1 / 8)) * polePair x ((73 / 100) ^ 2 / (1 / 8)) ≤ x (2 : Fin 3) := by
  let A : ℝ := (73 / 100) ^ 2 / (1 / 8)
  let a := dist x (pole A)
  let b := dist x (pole (-A))
  have ha' : 4804 / 1250 ≤ a := by
    have h := dist_pole_lower x A
    norm_num [A, a, hx] at h ⊢
    exact h
  have hb' : 4804 / 1250 ≤ b := by
    have h := dist_pole_lower x (-A)
    norm_num [A, b, hx] at h ⊢
    exact h
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 4804 / 1250).trans_le ha'
  have hb : 0 < b := (by norm_num : (0 : ℝ) < 4804 / 1250).trans_le hb'
  have hd : (4804 / 1250) * (4804 / 1250) * ((4804 / 1250) + (4804 / 1250)) ≤
      a * b * (a + b) :=
    mul_le_mul (mul_le_mul ha' hb' (by norm_num) ha.le) (add_le_add ha' hb')
      (by norm_num) (mul_nonneg ha.le hb.le)
  change ((73 / 100) / (1 / 8)) * (a⁻¹ - b⁻¹) ≤ _
  rw [reciprocal_diff ha hb (dist_pole_sq_diff x A)]
  calc
    _ ≤ ((73 / 100) / (1 / 8)) * ((4 * A * x (2 : Fin 3)) /
        ((4804 / 1250) * (4804 / 1250) * ((4804 / 1250) + (4804 / 1250)))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (by dsimp [A]; positivity) (by norm_num) hd
    _ ≤ _ := by
      norm_num [A]
      linarith

theorem height_div_32_le_imageKernel (x : Ambient 3) (hx : ‖x‖ = 42 / 100)
    (hz : 0 ≤ x (2 : Fin 3)) :
    x (2 : Fin 3) / 32 ≤ imageKernel x := by
  have hmain := polePair_near_lower x hx hz
  have himage := polePair_image_upper x hx hz
  unfold imageKernel
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ x (2 : Fin 3) / 2 := by
      nlinarith [mul_nonneg hz (sub_nonneg.mpr Real.pi_lt_four.le)]
    _ ≤ _ := by linarith

/-- The reflected pair gives zero trace on the flat base of the
half-ball. -/
theorem imageKernel_on_base (x : Ambient 3) (hz : x (2 : Fin 3) = 0) :
    imageKernel x = 0 := by
  have hPair (c : ℝ) : polePair x c = 0 := by
    have h := dist_pole_sq_diff x c
    rw [hz, mul_zero, sub_eq_zero] at h
    have heq := (sq_eq_sq₀ (dist_nonneg : 0 ≤ dist x (pole (-c))) dist_nonneg).mp h
    rw [polePair, heq, sub_self]
  rw [imageKernel, hPair, hPair, mul_zero, sub_zero, zero_div]

private theorem dist_pole_sq (x : Ambient 3) (c : ℝ) :
    dist x (pole c)^2 = ‖x‖^2 + c^2 - 2*c*x (2 : Fin 3) := by
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [pole]
  ring

private theorem kelvin_dist_pole (x : Ambient 3) {R c : ℝ}
    (hR : 0 < R) (hc : c ≠ 0) (hx : ‖x‖ = R) :
    dist x (pole (R^2/c)) = (R/|c|) * dist x (pole c) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg hR.le (abs_nonneg _)) dist_nonneg)).mp
  rw [mul_pow, div_pow, sq_abs, dist_pole_sq, dist_pole_sq, hx]
  field_simp
  ring

/-- The Kelvin correction cancels both pole terms on the spherical
boundary. The identity holds on the entire sphere. -/
theorem imageKernel_on_outer_sphere (x : Ambient 3) (hx : ‖x‖ = 73/100) :
    imageKernel x = 0 := by
  have hp := kelvin_dist_pole x (show (0:ℝ) < 73/100 by norm_num)
    (show (1/8:ℝ) ≠ 0 by norm_num) hx
  have hm := kelvin_dist_pole x (show (0:ℝ) < 73/100 by norm_num)
    (show (-(1/8):ℝ) ≠ 0 by norm_num) hx
  have hR : (73/100:ℝ)/(1/8) ≠ 0 := by norm_num
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)] at hp
  rw [div_neg, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)] at hm
  unfold imageKernel polePair
  rw [hp, hm, mul_inv_rev, mul_inv_rev, mul_sub]
  rw [mul_left_comm ((73/100:ℝ)/(1/8)), mul_inv_cancel₀ hR, mul_one,
    mul_left_comm ((73/100:ℝ)/(1/8)), mul_inv_cancel₀ hR, mul_one, sub_self, zero_div]

/-- The true Brownian Green potential for the axial comparison pole is
less than one outside the comparison sphere, by free-space domination. -/
theorem brownianGreen3_axial_lt_one (D : Set (Ambient 3)) (x : Ambient 3)
    (hx : 42/100 ≤ ‖x‖) : brownianGreen3 D (pole (1/8)) x < 1 := by
  have hDist : 59/200 ≤ dist x (pole (1/8)) := by
    have h := dist_pole_lower' x (1/8)
    norm_num at h
    linarith
  have hMul : 1 < 4*Real.pi*dist x (pole (1/8)) := by
    have h₁ := mul_le_mul_of_nonneg_left hDist (show 0 ≤ 4*Real.pi by positivity)
    have h₂ := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (59/200:ℝ) by norm_num)
    nlinarith only [h₁, h₂]
  apply (sub_le_self _ ENNReal.toReal_nonneg).trans_lt
  exact (div_lt_iff₀ (zero_lt_one.trans hMul)).mpr (by simpa using hMul)

/-- The comparison half-ball in the translated site coordinates. -/
def comparisonHalfBall : Set (Ambient 3) :=
  {x | 0 < x (2 : Fin 3)} ∩ Metric.ball 0 (73/100)

private theorem isOpen_comparisonHalfBall : IsOpen comparisonHalfBall :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).inter
    Metric.isOpen_ball

private theorem pole_mem_comparisonHalfBall : pole (1/8) ∈ comparisonHalfBall := by
  constructor
  · change 0 < pole (1/8) (2 : Fin 3)
    norm_num [pole]
  · rw [Metric.mem_ball, dist_zero_right, norm_pole]
    norm_num

private theorem norm_le_of_mem_closure_halfBall {x : Ambient 3}
    (hx : x ∈ closure comparisonHalfBall) : ‖x‖ ≤ 73/100 := by
  exact (closure_minimal (t := {y : Ambient 3 | ‖y‖ ≤ 73/100})
    (fun y hy => le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hy.2))
    (isClosed_le continuous_norm continuous_const)) hx

private theorem nonneg_height_of_mem_closure_halfBall {x : Ambient 3}
    (hx : x ∈ closure comparisonHalfBall) : 0 ≤ x (2 : Fin 3) := by
  exact (closure_minimal (t := {y : Ambient 3 | 0 ≤ y (2 : Fin 3)})
    (fun y (hy : y ∈ comparisonHalfBall) =>
      show 0 ≤ y (2 : Fin 3) from le_of_lt (show 0 < y (2 : Fin 3) from hy.1))
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))) hx

private def reflect (x : Ambient 3) : Ambient 3 := WithLp.toLp 2 ![x 0, x 1, -x 2]

private theorem reflect_dist (x y : Ambient 3) : dist (reflect x) (reflect y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, reflect]
  ring

private theorem reflect_zero : reflect 0 = 0 := by
  ext i
  fin_cases i <;> simp [reflect]

private theorem reflect_norm (x : Ambient 3) : ‖reflect x‖ = ‖x‖ := by
  simpa only [reflect_zero, dist_zero_right] using reflect_dist x 0

private theorem reflect_fixed {x : Ambient 3} (h : x (2 : Fin 3) = 0) : reflect x = x := by
  ext i
  fin_cases i <;> simp [reflect, h]

private theorem reflect_pole (c : ℝ) : reflect (pole c) = pole (-c) := by
  ext i
  fin_cases i <;> simp [reflect, pole]

private theorem reflect_smul (a : ℝ) (x : Ambient 3) :
    reflect (a • x) = a • reflect x := by
  ext i
  fin_cases i <;> simp [reflect]

private def imagePoint (x : Ambient 3) : Ambient 3 := inversion 0 (73/100) x

private theorem reflect_imagePoint (x : Ambient 3) :
    reflect (imagePoint x) = imagePoint (reflect x) := by
  simp [imagePoint, inversion, reflect_smul, reflect_norm]

private theorem imagePoint_pole (c : ℝ) (hc : c ≠ 0) :
    imagePoint (pole c) = pole ((73/100)^2/c) := by
  ext i
  fin_cases i <;> simp [imagePoint, inversion, pole]
  rw [div_pow, sq_abs]
  field_simp

private theorem imagePoint_norm (x : Ambient 3) :
    ‖imagePoint x‖ = (73/100)^2/‖x‖ := by
  simpa only [imagePoint, dist_zero_right] using
    dist_inversion_center (0 : Ambient 3) x (73/100)

private theorem newtonKelvin (x y : Ambient 3) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((73/100)/‖x‖) * newtonKernel3 y (imagePoint x) =
      ((73/100)/‖y‖) * newtonKernel3 (imagePoint y) x := by
  have hd := dist_inversion_mul_dist_center_eq (R := (73/100 : ℝ)) hx hy
  rw [dist_zero_right, dist_zero_right] at hd
  change dist (imagePoint x) y * ‖x‖ = dist x (imagePoint y) * ‖y‖ at hd
  unfold newtonKernel3
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [mul_one]
  congr 1
  calc
    ‖x‖ * (4 * Real.pi * dist (imagePoint x) y) =
        4 * Real.pi * (dist (imagePoint x) y * ‖x‖) := by ring
    _ = 4 * Real.pi * (dist x (imagePoint y) * ‖y‖) := by rw [hd]
    _ = _ := by ring

private theorem halfBall_frontier :
    ∀ᵐ y ∂harmonicMeasure comparisonHalfBall (pole (1/8)),
      y (2 : Fin 3) = 0 ∨ ‖y‖ = 73/100 := by
  filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl isOpen_comparisonHalfBall
    pole_mem_comparisonHalfBall)] with y hy
  have hz := nonneg_height_of_mem_closure_halfBall hy.1
  have hn := norm_le_of_mem_closure_halfBall hy.1
  by_contra! h
  apply hy.2
  rw [isOpen_comparisonHalfBall.interior_eq]
  exact ⟨lt_of_le_of_ne hz (Ne.symm h.1), by
    simpa only [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hn h.2⟩

private theorem halfBall_boundary_kernel (x y : Ambient 3) (hx : x ≠ 0)
    (hy : y (2 : Fin 3) = 0 ∨ ‖y‖ = 73/100) :
    newtonKernel3 y x = newtonKernel3 y (reflect x) + (73/100)/‖x‖ *
      (newtonKernel3 y (imagePoint x) - newtonKernel3 y (imagePoint (reflect x))) := by
  rcases hy with hy | hy
  · have hd (z : Ambient 3) : newtonKernel3 y (reflect z) = newtonKernel3 y z := by
      have he := reflect_dist z y
      rw [reflect_fixed hy] at he
      simp only [newtonKernel3, he]
    rw [← reflect_imagePoint, hd, hd, sub_self, mul_zero, add_zero]
  · have hy0 : y ≠ 0 := by
      rintro rfl
      norm_num at hy
    have hRx0 : reflect x ≠ 0 := by
      intro he
      apply hx
      apply norm_eq_zero.mp
      rw [← reflect_norm, he, norm_zero]
    have hFix : imagePoint y = y := inversion_of_mem_sphere (by
      simpa only [Metric.mem_sphere, dist_zero_right] using hy)
    have hK₁ := newtonKelvin x y hx hy0
    have hK₂ := newtonKelvin (reflect x) y hRx0 hy0
    rw [hFix, hy, div_self (by norm_num : (73/100 : ℝ) ≠ 0), one_mul] at hK₁ hK₂
    rw [reflect_norm] at hK₂
    rw [mul_sub, hK₁, hK₂]
    ring

private theorem newton_reflect_pole (c : ℝ) (x : Ambient 3) :
    newtonKernel3 (pole c) (reflect x) = newtonKernel3 (pole (-c)) x := by
  have hd := reflect_dist x (pole (-c))
  rw [reflect_pole, neg_neg] at hd
  simp only [newtonKernel3, hd]

/-- Identification of the axial image expression with the actual killed
Brownian Green. The exterior image points are averaged using zero exterior
occupation and continuity of the exit potential off the frontier. -/
theorem brownianGreen3_comparisonHalfBall_eq_imageKernel {x : Ambient 3}
    (hx : x ∈ comparisonHalfBall) :
    brownianGreen3 comparisonHalfBall (pole (1/8)) x = imageKernel x := by
  let p := pole (1/8)
  have hp : p ∈ comparisonHalfBall := pole_mem_comparisonHalfBall
  have hOpen := isOpen_comparisonHalfBall
  have hFin := euclideanWiener_ae_finiteExit (by norm_num : 0 < 3) p
    (Metric.isBounded_ball.subset (inter_subset_right : comparisonHalfBall ⊆ _))
  have hZ : 0 < x (2 : Fin 3) := hx.1
  have hN : ‖x‖ < 73/100 := by simpa only [Metric.mem_ball, dist_zero_right] using hx.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hZ
  have hRx0 : reflect x ≠ 0 := by
    intro he
    apply hx0
    exact norm_eq_zero.mp (by rw [← reflect_norm, he, norm_zero])
  have hp0 : p ≠ 0 := by
    intro he
    have hh := norm_pole (1/8)
    change ‖p‖ = |(1/8 : ℝ)| at hh
    norm_num [he] at hh
  have hOut₁ : reflect x ∉ closure comparisonHalfBall := by
    intro h
    have hh := nonneg_height_of_mem_closure_halfBall h
    have : 0 ≤ -x (2 : Fin 3) := by simpa [reflect] using hh
    linarith
  have hOut₂ : imagePoint x ∉ closure comparisonHalfBall := by
    intro h
    have hh := norm_le_of_mem_closure_halfBall h
    rw [imagePoint_norm, div_le_iff₀ (norm_pos_iff.mpr hx0)] at hh
    nlinarith only [hh, mul_lt_mul_of_pos_left hN (show (0 : ℝ) < 73/100 by norm_num)]
  have hOut₃ : imagePoint (reflect x) ∉ closure comparisonHalfBall := by
    intro h
    have hh := norm_le_of_mem_closure_halfBall h
    rw [imagePoint_norm, reflect_norm, div_le_iff₀ (norm_pos_iff.mpr hx0)] at hh
    nlinarith only [hh, mul_lt_mul_of_pos_left hN (show (0 : ℝ) < 73/100 by norm_num)]
  have hR₁ := integral_exit_newtonKernel3_of_notMem_closure hOpen hp hOut₁ hFin
  have hR₂ := integral_exit_newtonKernel3_of_notMem_closure hOpen hp hOut₂ hFin
  have hR₃ := integral_exit_newtonKernel3_of_notMem_closure hOpen hp hOut₃ hFin
  rw [(brownianGreen3_pointwise_formula hOpen hp hx hFin).2]
  have hF := integral_congr_ae (halfBall_frontier.mono fun y hy => halfBall_boundary_kernel x y hx0 hy)
  have hSub : Integrable (fun y => newtonKernel3 y (imagePoint x) -
      newtonKernel3 y (imagePoint (reflect x))) (harmonicMeasure comparisonHalfBall p) :=
    hR₂.1.sub hR₃.1
  have hIntMul := hSub.const_mul ((73/100)/‖x‖)
  rw [hF, integral_add hR₁.1 hIntMul, integral_const_mul, integral_sub hR₂.1 hR₃.1,
    hR₁.2, hR₂.2, hR₃.2]
  have hpNorm : ‖p‖ = 1/8 := by norm_num [p, norm_pole]
  have hK₁ := newtonKelvin x p hx0 hp0
  have hK₂ := newtonKelvin (reflect x) p hRx0 hp0
  rw [reflect_norm] at hK₂
  rw [mul_sub, hK₁, hK₂, hpNorm]
  change newtonKernel3 (pole (1/8)) x - (newtonKernel3 (pole (1/8)) (reflect x) +
    (((73/100)/(1/8)) * newtonKernel3 (imagePoint (pole (1/8))) x -
    ((73/100)/(1/8)) * newtonKernel3 (imagePoint (pole (1/8))) (reflect x))) = imageKernel x
  rw [imagePoint_pole (1/8) (by norm_num), newton_reflect_pole, newton_reflect_pole]
  simp only [newtonKernel3, imageKernel, polePair, div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- The true half-ball Green has the required lower bound on the comparison cap. -/
theorem height_div_32_le_brownianGreen3_halfBall (x : Ambient 3)
    (hx : ‖x‖ = 42/100) (hz : 0 < x (2 : Fin 3)) :
    x (2 : Fin 3)/32 ≤ brownianGreen3 comparisonHalfBall (pole (1/8)) x := by
  rw [brownianGreen3_comparisonHalfBall_eq_imageKernel
    (show x ∈ comparisonHalfBall from ⟨hz, by norm_num [Metric.mem_ball, hx]⟩)]
  exact height_div_32_le_imageKernel x hx hz.le

/-- The same lower estimate holds for the actual old fluid whenever it
contains the comparison half-ball in these coordinates. -/
theorem height_div_32_le_brownianGreen3_of_subset_halfBall {D : Set (Ambient 3)}
    (hD : IsOpen D) (hsub : comparisonHalfBall ⊆ D)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 (pole (1/8)), exitTime D w ≠ ⊤)
    {x : Ambient 3} (hx : ‖x‖ = 42/100) (hz : 0 < x (2 : Fin 3)) :
    x (2 : Fin 3)/32 ≤ brownianGreen3 D (pole (1/8)) x := by
  have hMem : x ∈ comparisonHalfBall := ⟨hz, by norm_num [Metric.mem_ball, hx]⟩
  have hxp : x ≠ pole (1/8) := by
    rintro rfl
    norm_num only [norm_pole, abs_of_nonneg (show (0 : ℝ) ≤ 1/8 by norm_num)] at hx
  have hFinBall := hFin.mono fun w hw =>
    ne_top_of_le_ne_top hw (exitTime_mono_domain hsub w)
  exact (height_div_32_le_brownianGreen3_halfBall x hx hz).trans
    (brownianGreen3_mono_domain isOpen_comparisonHalfBall hD hsub pole_mem_comparisonHalfBall
      hMem hxp hFinBall hFin)

end

end ABG4.PhysicalFarGreen
