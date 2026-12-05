module

public import ABG4.RellichR42LiftCutoffs
public import ABG4.RellichR42TraceOld

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic InnerProductSpace Metric Set
open scoped ContDiff Gradient Laplacian

noncomputable section

private theorem periodic_vertical_sub_one_bound_for_lift (p : Phase) {z : ℝ} (hz : 0 ≤ z) :
    |vertical p z - 1| ≤ 25 := by
  have hcount (m : ℕ) (hm : m ∈ shells) : 0 < (modes m).card := by
    simp only [shells, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hmass (m : ℕ) (hm : m ∈ shells) :
      ∑ k ∈ modes m, |weight m| = |(numerator m : ℝ)|/10000000 := by
    have hcard : 0 < ((modes m).card : ℝ) := by exact_mod_cast hcount m hm
    simp only [Finset.sum_const, nsmul_eq_mul, weight, abs_div, abs_of_pos hcard,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000000)]
    field_simp [hcard.ne']
  have hsum : (∑ m ∈ shells, |(numerator m : ℝ)| / 10000000) ≤ 5 := by
    norm_num [shells, numerator, Finset.sum_insert]
  rw [vertical_eq_sum, add_sub_cancel_left]
  calc
    _ ≤ ∑ m ∈ shells, ∑ k ∈ modes m, |weight m| * 5 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hm25 : (m : ℝ) ≤ 25 := by
        simp only [shells, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
      have hs : Real.sqrt (m:ℝ) ≤ 5 := by
        apply (Real.sqrt_le_left (by norm_num)).2
        exact hm25.trans_eq (by norm_num)
      have hmode : |phaseMode k m p z| ≤ 1 := by
        rw [phaseMode, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Real.sqrt_nonneg _)) hz))
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hmode).trans hs) (abs_nonneg _)
    _ = (∑ m ∈ shells, |(numerator m : ℝ)| / 10000000) * 5 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.sum_mul, hmass m hm]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (by norm_num)).trans_eq (by norm_num)

private theorem r42Horizontal_vertical_dir :
    r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  ext i
  fin_cases i <;> norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem vertical_dir_height :
    (EuclideanSpace.basisFun (Fin 3) ℝ 2) 2 = 1 := by
  norm_num [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem r42B_vertical_bound_for_lift (y : Space) (hy : -2*epsilon ≤ y 2) :
    |fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ 2)| ≤ 25 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let x := r42Horizontal y
  let z := y 2
  have hz : 0 ≤ z/epsilon+2 := by
    have h := (le_div_iff₀ epsilon_pos).2 hy
    linarith only [h]
  have hEq (s : ℝ) : r42B (y + s • e) = scaledG x (z+s) - (z+s) := by
    unfold r42B
    rw [map_add, map_smul, r42Horizontal_vertical_dir, smul_zero, add_zero]
    change scaledG x (z + s * e 2) - (z + s * e 2) = _
    rw [vertical_dir_height, mul_one]
  have hline : HasDerivAt (fun s : ℝ ↦ y + s • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
  have hb : HasFDerivAt r42B (fderiv ℝ r42B y) (y + (0:ℝ) • e) := by
    simpa only [zero_smul, add_zero] using
      ((r42B_contDiff.differentiable (by norm_num) y).hasFDerivAt)
  have hLeft := hb.comp_hasDerivAt 0 hline
  have hz' : HasDerivAt (fun s : ℝ ↦ z+s) 1 0 := (hasDerivAt_id 0).const_add z
  have hs : HasDerivAt (scaledG x) (vertical (scaledPhase x) (z/epsilon+2)) (z+0) := by
    simpa only [add_zero] using scaledG_vertical x z
  have hRight := (hs.comp 0 hz').sub hz'
  have heq : (fderiv ℝ r42B y) e = vertical (scaledPhase x) (z/epsilon+2) - 1 := by
    have hL : HasDerivAt (fun s : ℝ ↦ scaledG x (z+s) - (z+s)) ((fderiv ℝ r42B y) e) 0 := by
      convert hLeft using 1
      funext s
      exact (hEq s).symm
    simpa only [mul_one] using hL.unique hRight
  change |fderiv ℝ r42B y e| ≤ _
  rw [heq]
  exact periodic_vertical_sub_one_bound_for_lift _ hz

private theorem r42_liftField_old_deriv {D : Set Space} {o y : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ p ∈ D, -H ≤ planarHeight p) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ p, ‖p-o‖ ≤ (74/100:ℝ)*t → (p ∈ D ↔ 0 < plateHeight r42Normal (p-o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0) (hy : ‖y‖ ≤ 47/100) :
    ‖fderiv ℝ (r42OddOld D o t lam) y‖ ≤ (2:ℝ)^20 := by
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative hn ht hlam hRight hc h0 hz hs hl
  have h := norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 hn hc h0 hz hs hl hNorm hy
    (k := 1) (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  exact h.trans (by norm_num)

private theorem r42Alpha_for_lift_contDiffAt {U : Space → ℝ} {y : Space}
    (h : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y))) :
    ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y := by
  have h' : ContDiffAt ℝ 2 (fderiv ℝ U) (r42Plate (r42Horizontal y)) :=
    h.fderiv_right (by norm_num)
  exact (h'.comp y (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const

/-- The actual comparator has ample first derivative control for a lift
whose thickness is on the order of the triangulation mesh. -/
theorem r42ComparisonField_lift_gradient_bound
    {D : Set Space} {o y : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ p ∈ D, -H ≤ planarHeight p) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ p, ‖p-o‖ ≤ (74/100:ℝ)*t → (p ∈ D ↔ 0 < plateHeight r42Normal (p-o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0) (hy : ‖y‖ ≤ 47/100) (hyz : -2*epsilon ≤ y 2) :
    ‖∇ (r42ComparisonField D o t lam) y‖ ≤ (2:ℝ)^23 := by
  let U := r42OddOld D o t lam
  let A := r42Alpha U ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hpR : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 := by
    rw [r42Plate_norm_for_lift]
    exact (r42Horizontal_norm_le y).trans hy
  have hOld := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  have hp : r42Plate (r42Horizontal y) ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hpR.trans_lt (by norm_num)
  have hyBall : y ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hy.trans_lt (by norm_num)
  have hPlate : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y)) :=
    ((hOld.2 _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  have hU : ContDiffAt ℝ 2 U y := (hOld.1 y hyBall).1
  have hA : ContDiffAt ℝ 2 A y := r42Alpha_for_lift_contDiffAt hPlate
  have hχ : ContDiffAt ℝ 2 χ y := (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hB : ContDiffAt ℝ 2 r42B y := r42B_contDiff.contDiffAt
  have hUw := r42_liftField_old_deriv hD hUpper hLower hCont ht hlam hOldGeometry hRight hy
  have hα : |A y| ≤ 128 :=
    r42Alpha_abs_le_at_47_100 hD hUpper hLower hCont ht hlam hOldGeometry hRight hpR
  have hαχ : |A y * χ y| ≤ 128 := by
    have hχ0 := cutoff_bounds (r42Horizontal y)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ χ y from hχ0.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχ0.2).trans hα
  have hb : |r42B y| ≤ 6 * epsilon := scaledG_sub_height_bound _ hyz
  have hdχ (i : Fin 3) : |(fderiv ℝ χ y) (e i)| ≤ (15/4)/width := by
    unfold χ
    rw [fderiv_comp y (cutoff_contDiff.differentiable (by norm_num) _) r42Horizontal.differentiableAt,
      ContinuousLinearMap.comp_apply, r42Horizontal.fderiv, ← Real.norm_eq_abs]
    apply ((fderiv ℝ cutoff (r42Horizontal y)).le_opNorm _).trans
    exact (mul_le_mul_of_nonneg_left ((r42Horizontal_norm_le (e i)).trans_eq (e.norm_eq_one i))
      (norm_nonneg _)).trans (by simpa only [mul_one] using cutoff_fderiv_bound (r42Horizontal y))
  have hdα (i : Fin 3) : |(fderiv ℝ A y) (e i)| ≤ (2:ℝ)^30 := by
    fin_cases i
    · exact r42Alpha_horizontal_derivative_bound hD hUpper hLower hCont ht hlam hOldGeometry hRight hpR 0
    · exact r42Alpha_horizontal_derivative_bound hD hUpper hLower hCont ht hlam hOldGeometry hRight hpR 1
    · have hF : ContDiffAt ℝ 2 (r42Alpha U) (r42Horizontal y) :=
        (((hPlate.fderiv_right (m := 2) (by norm_num)).comp _ r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const)
      change |fderiv ℝ (r42Alpha U ∘ r42Horizontal) y (EuclideanSpace.basisFun (Fin 3) ℝ 2)| ≤ _
      rw [fderiv_comp y (hF.differentiableAt (by norm_num)) r42Horizontal.differentiableAt,
        ContinuousLinearMap.comp_apply, r42Horizontal.fderiv, r42Horizontal_vertical_dir,
        map_zero, abs_zero]
      norm_num
  have hExp : Real.exp (-(y 2 / epsilon + 2)) ≤ 1 := by
    have hv : (-2:ℝ) ≤ y 2 / epsilon := (le_div_iff₀ epsilon_pos).2 hyz
    exact Real.exp_le_one_iff.2 (by linarith only [hv])
  have hB' (i : Fin 3) : |(fderiv ℝ r42B y) (e i)| ≤ 25 := by
    have hhor (j : Fin 2) :
        |(fderiv ℝ r42B y) (e j.castSucc)| ≤ 25 :=
      (r42B_horizontal_derivative_bound y hyz j).trans
        ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 9) hExp).trans (by norm_num))
    fin_cases i
    · exact hhor 0
    · exact hhor 1
    · exact r42B_vertical_bound_for_lift y hyz
  have hχ0 := cutoff_bounds (r42Horizontal y)
  have hsplit (i : Fin 3) :
      (fderiv ℝ (r42ComparisonField D o t lam) y) (e i) =
      (fderiv ℝ U y) (e i) +
      ((fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)) * r42B y +
      (A y * χ y) * (fderiv ℝ r42B y) (e i) := by
    change (fderiv ℝ (fun x ↦ U x + (A x * χ x) * r42B x) y) (e i) = _
    rw [fderiv_fun_add (hU.differentiableAt (by norm_num))
      ((hA.mul hχ).mul hB |>.differentiableAt (by norm_num)),
      fderiv_fun_mul ((hA.mul hχ).differentiableAt (by norm_num)) (hB.differentiableAt (by norm_num)),
      fderiv_fun_mul (hA.differentiableAt (by norm_num)) (hχ.differentiableAt (by norm_num))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hEach (i : Fin 3) : |(fderiv ℝ (r42ComparisonField D o t lam) y) (e i)| ≤ (2:ℝ)^21 := by
    rw [hsplit i]
    have h₁ : |(fderiv ℝ U y) (e i)| ≤ (2:ℝ)^20 := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ U y).le_opNorm _).trans (by rwa [e.norm_eq_one, mul_one])
    have h₂ : |(fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)| ≤
        (2:ℝ)^30 + 128 * ((15/4)/width) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ χ y from hχ0.1)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hχ0.2).trans (hdα i))
        (mul_le_mul hα (hdχ i) (abs_nonneg _) (by norm_num))
    have h₃ : |((fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)) * r42B y| ≤
        ((2:ℝ)^30 + 128 * ((15/4)/width)) * (6 * epsilon) := by
      rw [abs_mul]
      exact mul_le_mul h₂ hb (abs_nonneg _) (by norm_num [width, Certificate.w])
    have h₄ : |(A y * χ y) * (fderiv ℝ r42B y) (e i)| ≤ 128 * 25 := by
      rw [abs_mul]
      exact mul_le_mul hαχ (hB' i) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₃)) h₄).trans ?_)
    norm_num [width, epsilon, Certificate.w, Certificate.eps]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hProj (i : Fin 3) : (∇ (r42ComparisonField D o t lam) y) i =
      (fderiv ℝ (r42ComparisonField D o t lam) y) (e i) := by
    rw [← inner_gradient_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp
  simp only [hProj]
  have hSq (i : Fin 3) : ((fderiv ℝ (r42ComparisonField D o t lam) y) (e i))^2 ≤ ((2:ℝ)^21)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hEach i)
  linarith only [hSq 0, hSq 1, hSq 2]

theorem r42_flat_comparator_lift_gradient_bound {U : Space → ℝ} {y : Space}
    (hOld : HarmonicOnNhd U (ball 0 (74/100)) ∧ ContDiffOn ℝ ∞ U (ball 0 (74/100)))
    (hUw : ‖fderiv ℝ U y‖ ≤ (2:ℝ)^20)
    (hAlpha : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 → |r42Alpha U (r42Horizontal y)| ≤ 128)
    (hAlphaD : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 →
      ‖fderiv ℝ (r42Alpha U) (r42Horizontal y)‖ ≤ (2:ℝ)^30)
    (hy : ‖y‖ ≤ 47/100) (hyz : -2*epsilon ≤ y 2) :
    ‖∇ (fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x) y‖ ≤ (2:ℝ)^23 := by
  let A := r42Alpha U ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hpR : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 := by
    rw [r42Plate_norm_for_lift]
    exact (r42Horizontal_norm_le y).trans hy
  have hp : r42Plate (r42Horizontal y) ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hpR.trans_lt (by norm_num)
  have hyBall : y ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hy.trans_lt (by norm_num)
  have hPlate : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y)) :=
    ((hOld.2 _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  have hU : ContDiffAt ℝ 2 U y := (hOld.1 y hyBall).1
  have hA : ContDiffAt ℝ 2 A y := r42Alpha_for_lift_contDiffAt hPlate
  have hA2 : ContDiffAt ℝ 2 (r42Alpha U) (r42Horizontal y) :=
    (((hPlate.fderiv_right (m := 2) (by norm_num)).comp _ r42Plate.contDiff.contDiffAt).clm_apply
      contDiffAt_const)
  have hχ : ContDiffAt ℝ 2 χ y := (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hB : ContDiffAt ℝ 2 r42B y := r42B_contDiff.contDiffAt
  have hα : |A y| ≤ 128 := hAlpha hpR
  have hαχ : |A y * χ y| ≤ 128 := by
    have hχ0 := cutoff_bounds (r42Horizontal y)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ χ y from hχ0.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχ0.2).trans hα
  have hb : |r42B y| ≤ 6 * epsilon := scaledG_sub_height_bound _ hyz
  have hdχ (i : Fin 3) : |(fderiv ℝ χ y) (e i)| ≤ (15/4)/width := by
    unfold χ
    rw [fderiv_comp y (cutoff_contDiff.differentiable (by norm_num) _) r42Horizontal.differentiableAt,
      ContinuousLinearMap.comp_apply, r42Horizontal.fderiv, ← Real.norm_eq_abs]
    apply ((fderiv ℝ cutoff (r42Horizontal y)).le_opNorm _).trans
    exact (mul_le_mul_of_nonneg_left ((r42Horizontal_norm_le (e i)).trans_eq (e.norm_eq_one i))
      (norm_nonneg _)).trans (by simpa only [mul_one] using cutoff_fderiv_bound (r42Horizontal y))
  have hdα (i : Fin 3) : |(fderiv ℝ A y) (e i)| ≤ (2:ℝ)^30 := by
    rw [fderiv_comp y (hA2.differentiableAt (by norm_num)) r42Horizontal.differentiableAt,
      ContinuousLinearMap.comp_apply, r42Horizontal.fderiv, ← Real.norm_eq_abs]
    have hLimit := (r42Horizontal_norm_le (e i)).trans_eq (e.norm_eq_one i)
    exact ((fderiv ℝ (r42Alpha U) (r42Horizontal y)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hLimit).trans (hAlphaD hpR))
  have hExp : Real.exp (-(y 2 / epsilon + 2)) ≤ 1 := by
    have hv : (-2:ℝ) ≤ y 2 / epsilon := (le_div_iff₀ epsilon_pos).2 hyz
    exact Real.exp_le_one_iff.2 (by linarith only [hv])
  have hB' (i : Fin 3) : |(fderiv ℝ r42B y) (e i)| ≤ 25 := by
    have hhor (j : Fin 2) :
        |(fderiv ℝ r42B y) (e j.castSucc)| ≤ 25 :=
      (r42B_horizontal_derivative_bound y hyz j).trans
        ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 9) hExp).trans (by norm_num))
    fin_cases i
    · exact hhor 0
    · exact hhor 1
    · exact r42B_vertical_bound_for_lift y hyz
  have hχ0 := cutoff_bounds (r42Horizontal y)
  have hsplit (i : Fin 3) :
      (fderiv ℝ ((fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x)) y) (e i) =
      (fderiv ℝ U y) (e i) +
      ((fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)) * r42B y +
      (A y * χ y) * (fderiv ℝ r42B y) (e i) := by
    change (fderiv ℝ (fun x ↦ U x + (A x * χ x) * r42B x) y) (e i) = _
    rw [fderiv_fun_add (hU.differentiableAt (by norm_num))
      ((hA.mul hχ).mul hB |>.differentiableAt (by norm_num)),
      fderiv_fun_mul ((hA.mul hχ).differentiableAt (by norm_num)) (hB.differentiableAt (by norm_num)),
      fderiv_fun_mul (hA.differentiableAt (by norm_num)) (hχ.differentiableAt (by norm_num))]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hEach (i : Fin 3) : |(fderiv ℝ ((fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x)) y) (e i)| ≤ (2:ℝ)^21 := by
    rw [hsplit i]
    have h₁ : |(fderiv ℝ U y) (e i)| ≤ (2:ℝ)^20 := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ U y).le_opNorm _).trans (by rwa [e.norm_eq_one, mul_one])
    have h₂ : |(fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)| ≤
        (2:ℝ)^30 + 128 * ((15/4)/width) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ χ y from hχ0.1)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hχ0.2).trans (hdα i))
        (mul_le_mul hα (hdχ i) (abs_nonneg _) (by norm_num))
    have h₃ : |((fderiv ℝ A y) (e i) * χ y + A y * (fderiv ℝ χ y) (e i)) * r42B y| ≤
        ((2:ℝ)^30 + 128 * ((15/4)/width)) * (6 * epsilon) := by
      rw [abs_mul]
      exact mul_le_mul h₂ hb (abs_nonneg _) (by norm_num [width, Certificate.w])
    have h₄ : |(A y * χ y) * (fderiv ℝ r42B y) (e i)| ≤ 128 * 25 := by
      rw [abs_mul]
      exact mul_le_mul hαχ (hB' i) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₃)) h₄).trans ?_)
    norm_num [width, epsilon, Certificate.w, Certificate.eps]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hProj (i : Fin 3) : (∇ ((fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x)) y) i =
      (fderiv ℝ ((fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x)) y) (e i) := by
    rw [← inner_gradient_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp
  simp only [hProj]
  have hSq (i : Fin 3) : ((fderiv ℝ ((fun x ↦ U x + r42TaperedAlpha U (r42Horizontal x) * r42B x)) y) (e i))^2 ≤ ((2:ℝ)^21)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hEach i)
  linarith only [hSq 0, hSq 1, hSq 2]

#print axioms r42ComparisonField_lift_gradient_bound

end

end ABG4.Periodic
