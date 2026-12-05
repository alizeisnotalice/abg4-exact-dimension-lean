module

public import ABG4.RellichR42CenteredFlux

@[expose] public section

namespace ABG4.Periodic

open ContinuousLinearMap Harmonic InnerProductSpace MeasureTheory Metric ReflectedKernel Set
open TaperedGenerator
open scoped ContDiff Gradient

noncomputable section

/-- The tapered model in the orthonormal site coordinates. -/
def r42AmbientTaperedField (y : Space) : ℝ := field (r42Horizontal y) (y 2)

theorem contDiff_r42AmbientTaperedField : ContDiff ℝ 2 r42AmbientTaperedField := by
  let Z : Space →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2
  exact field_contDiff.comp (r42Horizontal.contDiff.prodMk Z.contDiff)

theorem r42_ambient_tapered_field_fderiv_le (y : Space) (hy : -2*epsilon ≤ y 2) :
    ‖fderiv ℝ r42AmbientTaperedField y‖ ≤ 16 := by
  let Z : Space →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2
  let χ := cutoff ∘ r42Horizontal
  let G := fun v : Space ↦ scaledG (r42Horizontal v) (v 2)
  let L : Space →L[ℝ] Space := epsilon⁻¹ • ContinuousLinearMap.id ℝ Space
  let S := fun v ↦ (2:ℝ) • r42Normal + L v
  have hS (v : Space) : S v = scaledPoint (r42Horizontal v) (v 2) := by
    ext i
    fin_cases i <;>
      simp [S,L,scaledPoint,r42Horizontal,r42Normal,EuclideanSpace.basisFun_apply,
        EuclideanSpace.single,div_eq_inv_mul,add_comm]
  have hG (v : Space) : G v = epsilon * physicalG (S v) := by rw [hS]; rfl
  have hS₂ : 0 ≤ (S y) 2 := by
    rw [hS]
    change 0 ≤ y 2 / epsilon + 2
    have h := (le_div_iff₀ epsilon_pos).mpr (show -2*epsilon ≤ y 2 from hy)
    linarith
  have hSmooth := (physicalG_harmonic (S y) (mem_univ _)).1.differentiableAt (by norm_num)
  have hG' : HasFDerivAt G (fderiv ℝ physicalG (S y)) y := by
    have hfun : G = fun v ↦ epsilon * physicalG (S v) := funext hG
    rw [hfun]
    have he : epsilon • (fderiv ℝ physicalG (S y)).comp L = fderiv ℝ physicalG (S y) := by
      ext v
      change epsilon * fderiv ℝ physicalG (S y) (epsilon⁻¹ • v) = _
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ epsilon_pos.ne', one_mul]
    rw [← he]
    exact (hSmooth.hasFDerivAt.comp y (L.hasFDerivAt.const_add _)).const_mul epsilon
  have hχ' : DifferentiableAt ℝ χ y :=
    (cutoff_contDiff.differentiable (by norm_num) _).comp y r42Horizontal.differentiableAt
  have hWidth : 0 < width := width_pos
  have hχD : ‖fderiv ℝ χ y‖ ≤ (15/4)/width := by
    rw [fderiv_comp y (cutoff_contDiff.differentiable (by norm_num) _) r42Horizontal.differentiableAt,
      r42Horizontal.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(fderiv ℝ cutoff (r42Horizontal y)) (r42Horizontal v)‖ ≤ _
    exact ((fderiv ℝ cutoff (r42Horizontal y)).le_opNorm _).trans <|
      mul_le_mul (cutoff_fderiv_bound _) (r42Horizontal_norm_le v) (norm_nonneg _) (by positivity)
  have hZD : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v 2‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using PiLp.norm_apply_le v (2 : Fin 3)
  have hχ : 0 ≤ χ y ∧ χ y ≤ 1 := cutoff_bounds _
  have hF : r42AmbientTaperedField = Z + χ*(G-Z) := rfl
  rw [hF, fderiv_add Z.differentiableAt (hχ'.mul (hG'.differentiableAt.sub Z.differentiableAt)),
    fderiv_mul hχ' (hG'.differentiableAt.sub Z.differentiableAt),
    fderiv_sub hG'.differentiableAt Z.differentiableAt, hG'.fderiv, Z.fderiv]
  have he : Z + χ y • (fderiv ℝ physicalG (S y) - Z) + (G-Z) y • fderiv ℝ χ y =
      (1-χ y) • Z + χ y • fderiv ℝ physicalG (S y) + (G-Z) y • fderiv ℝ χ y := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    ring
  rw [← add_assoc, he]
  have hDel : |(G-Z) y| ≤ 6*epsilon := scaledG_sub_height_bound (r42Horizontal y) hy
  calc
    _ ≤ ‖(1-χ y) • Z‖ + ‖χ y • fderiv ℝ physicalG (S y)‖ + ‖(G-Z) y • fderiv ℝ χ y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1-χ y)*1 + χ y*10 + (6*epsilon)*((15/4)/width) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hχ.2),
        abs_of_nonneg hχ.1]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hZD (sub_nonneg.mpr hχ.2))
        (mul_le_mul_of_nonneg_left (physicalG_fderiv_norm_le_ten _ hS₂) hχ.1))
        (mul_le_mul hDel hχD (norm_nonneg _) (mul_nonneg (by norm_num) epsilon_pos.le))
    _ ≤ _ := by
      have hsmall : (6*epsilon)*((15/4)/width) ≤ 1 := by
        norm_num [width, epsilon, Certificate.w, Certificate.eps]
      linarith [hχ.2]

/-- The actual smoothed flux has the certified upper bound on the complete .47 site
window, including the taper and the flat part of the marked square. -/
theorem r42_model_flux_le_on_window
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y-o‖ ≤ (74/100:ℝ)*t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y-o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (p : Phase)
    (hR : ‖r42Plate (rellichHorizontalPoint p)‖ ≤ 47/100) :
    ‖r42ModelFluxVector D o t lam d p‖ ≤ 2048 := by
  let x := rellichHorizontalPoint p
  let r := taperRoot d x
  let G := r42AmbientTaperedField
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let a := r42Alpha (r42OddOld D o t lam) x
  let w := (p,r)
  let y := rellichCartesianPoint w
  have hEq : F = G ∘ rellichCartesianPoint := by
    ext ⟨u,z⟩
    change field (rellichHorizontalPoint u) z = r42AmbientTaperedField (rellichCartesianPoint (u,z))
    rw [← r42TracePoint_cartesian, r42AmbientTaperedField,
      r42TracePoint_horizontal, r42TracePoint_normal]
  have hDepth : -2*epsilon ≤ y 2 := (taperRoot_depth d x).1
  have hG := contDiff_r42AmbientTaperedField.differentiable (by norm_num) y
  have hv : ‖cartDerivativeVector (fderiv ℝ F w)‖^2 = cartGradSq F w := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hEq, cartGradSq_comp_cartesianPoint_eq_norm_gradient_at hG] at hv
  have hyGrad : ‖∇ r42AmbientTaperedField y‖ = ‖fderiv ℝ r42AmbientTaperedField y‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  change _ = ‖∇ r42AmbientTaperedField y‖^2 at hv
  rw [hyGrad] at hv
  have hV : ‖cartDerivativeVector (fderiv ℝ F w)‖ ≤ 16 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [hEq,hv]
    exact pow_le_pow_left₀ (norm_nonneg _) (r42_ambient_tapered_field_fderiv_le y hDepth) 2
  have ha := r42Alpha_abs_le_at_47_100 hD hUpper hLower hCont ht hlam hOldGeometry hRight hR
  have hC : r42ModelFluxVector D o t lam d p = a • cartDerivativeVector (fderiv ℝ F w) := by
    ext i
    rfl
  rw [hC, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ha hV (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by norm_num)

end

end ABG4.Periodic
