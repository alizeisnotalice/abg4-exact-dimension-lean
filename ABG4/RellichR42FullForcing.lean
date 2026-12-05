module

public import ABG4.RellichR42AlphaLaplacian
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open ContinuousLinearMap
open scoped ContDiff Laplacian Topology

noncomputable section

/-- The actual smooth comparison field in the pre-site flat-ball window. -/
def r42ComparisonFieldOf (U : Space → ℝ) (y : Space) : ℝ :=
  U y + r42TaperedAlpha U (r42Horizontal y) * r42B y

def r42ComparisonField (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  let U := r42OddOld D o t lam
  U y + r42TaperedAlpha U (r42Horizontal y) * r42B y

/-- Undifferentiated taper and Fourier perturbation times the bulk Laplacian
of the actual old normal derivative. -/
def r42BulkValueForcingOf (U : Space → ℝ) (y : Space) : ℝ :=
  cutoff (r42Horizontal y) * (Δ (r42Alpha U ∘ r42Horizontal)) y * r42B y

def r42BulkValueForcing (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  cutoff (r42Horizontal y) * (Δ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)) y * r42B y

private theorem contDiff_r42CartesianPoint : ContDiff ℝ 2 rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ 2 (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

private theorem r42Alpha_ambient_contDiffAt {U : Space → ℝ} {y : Space}
    (h : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y))) :
    ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y := by
  have h' : ContDiffAt ℝ 2 (fderiv ℝ U) (r42Plate (r42Horizontal y)) :=
    h.fderiv_right (by norm_num)
  exact (h'.comp y (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const

private theorem r42VanishDerivativeTwo {f : Ambient 2 → ℝ} {y : Space}
    (hf : DifferentiableAt ℝ f (r42Horizontal y)) :
    fderiv ℝ (f ∘ r42Horizontal) y (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  have hE : r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    ext i
    fin_cases i <;> norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [fderiv_comp y hf r42Horizontal.differentiableAt, comp_apply, r42Horizontal.fderiv, hE, map_zero]

/-- Exact decomposition into the five terms of the published (F) budget. -/
theorem laplacian_r42ComparisonFieldOf {U : Space → ℝ} {y : Space}
    (hU : HarmonicAt (U) y)
    (hPlate : ContDiffAt ℝ 3 (U) (r42Plate (r42Horizontal y))) :
    (Δ (r42ComparisonFieldOf U)) y =
      r42BulkValueForcingOf U y + r42MixedValueForcingOf U y +
      r42TaperValueForcingOf U y + r42BulkGradientForcingOf U y +
      r42RimGradientForcingOf U y := by
  let A := r42Alpha U ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  let B := r42B
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hA : ContDiffAt ℝ 2 A y := r42Alpha_ambient_contDiffAt hPlate
  have hχ : ContDiffAt ℝ 2 χ y := (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hB : ContDiffAt ℝ 2 B y := r42B_contDiff.contDiffAt
  have heq : r42ComparisonFieldOf U = U + (fun x ↦ A x * χ x * B x) := by rfl
  have hU₀ : (Δ U) y = 0 := hU.2.self_of_nhds
  have hB₀ : (Δ B) y = 0 := r42B_harmonic y
  have hχ0 : fderiv ℝ χ y (e 2) = 0 :=
    r42VanishDerivativeTwo (cutoff_contDiff.differentiable (by norm_num) _)
  have hA0 : fderiv ℝ A y (e 2) = 0 := by
    apply r42VanishDerivativeTwo
    have h' : ContDiffAt ℝ 2 (fderiv ℝ U) (r42Plate (r42Horizontal y)) :=
      hPlate.fderiv_right (by norm_num)
    exact ((h'.comp _ r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const
      (g := fun _ : Ambient 2 ↦ r42Normal)).differentiableAt (by norm_num)
  have hP (i : Fin 3) : fderiv ℝ (fun x ↦ A x * χ x) y (e i) =
      A y * fderiv ℝ χ y (e i) + χ y * fderiv ℝ A y (e i) := by
    rw [fderiv_fun_mul (hA.differentiableAt (by norm_num)) (hχ.differentiableAt (by norm_num))]
    rfl
  rw [heq, hU.1.laplacian_add ((hA.mul hχ).mul hB), hU₀,
    laplacian_product (hA.mul hχ) hB, hB₀, laplacian_product hA hχ]
  change _ = χ y * (Δ A) y * B y +
    (2 * B y * ∑ i : Fin 2, fderiv ℝ A y (e i.castSucc) * fderiv ℝ χ y (e i.castSucc)) +
    A y * (Δ χ) y * B y +
    (2 * χ y * ∑ i : Fin 2, fderiv ℝ A y (e i.castSucc) * fderiv ℝ B y (e i.castSucc)) +
    (2 * A y * ∑ i : Fin 2, fderiv ℝ χ y (e i.castSucc) * fderiv ℝ B y (e i.castSucc))
  dsimp only [e] at hP hχ0 hA0 ⊢
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, hP, hχ0, hA0,
    show (0 : Fin 2).castSucc = (0 : Fin 3) by rfl, show (1 : Fin 2).castSucc = (1 : Fin 3) by rfl]
  ring

theorem laplacian_r42ComparisonField {D : Set Space} {o y : Space} {t lam : ℝ}
    (hU : HarmonicAt (r42OddOld D o t lam) y)
    (hPlate : ContDiffAt ℝ 3 (r42OddOld D o t lam) (r42Plate (r42Horizontal y))) :
    (Δ (r42ComparisonField D o t lam)) y =
      r42BulkValueForcing D o t lam y + r42MixedValueForcing D o t lam y +
      r42TaperValueForcing D o t lam y + r42BulkGradientForcing D o t lam y +
      r42RimGradientForcing D o t lam y :=
  laplacian_r42ComparisonFieldOf hU hPlate

private theorem integral_sq_finite_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (f : Fin n → X → ℝ) (b : Fin n → ℝ) (hb : ∀ i, 0 < b i)
    (hI : ∀ i, Integrable (fun x ↦ (f i x)^2) μ)
    (hB : ∀ i, (∫ x, (f i x)^2 ∂μ) ≤ (b i)^2) :
    (∫ x, (∑ i, f i x)^2 ∂μ) ≤ (∑ i, b i)^2 := by
  let B := ∑ i, b i
  let p := fun x ↦ (∑ i, f i x)^2
  let q := fun x ↦ B * ∑ i, (f i x)^2 / b i
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ (hb i).le
  have hq : Integrable q μ :=
    (integrable_finsetSum _ (fun i _ ↦ (hI i).div_const (b i))).const_mul B
  have hpoint (x : X) : p x ≤ q x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (b i)) (fun i ↦ f i x / Real.sqrt (b i))
    have h₁ (i : Fin n) : Real.sqrt (b i) * (f i x / Real.sqrt (b i)) = f i x := by
      field_simp [(Real.sqrt_pos.2 (hb i)).ne']
    simp only [h₁, Real.sq_sqrt (hb _).le, div_pow] at h
    exact h
  by_cases hp : Integrable p μ
  · have hm := integral_mono_ae hp hq (Eventually.of_forall hpoint)
    change _ ≤ _
    refine hm.trans ?_
    dsimp only [q]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hI i).div_const (b i))]
    have hsum : (∑ i, ∫ x, (f i x)^2 / b i ∂μ) ≤ B := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_div, div_le_iff₀ (hb i)]
      exact (hB i).trans_eq (pow_two _)
    exact (mul_le_mul_of_nonneg_left hsum hB₀).trans_eq (pow_two _).symm
  · change (∫ x, p x ∂μ) ≤ _
    rw [integral_undef hp]
    exact sq_nonneg _

private def r42ForcingComponent (U : Space → ℝ) :
    Fin 5 → Space → ℝ :=
  ![r42BulkValueForcingOf U, r42MixedValueForcingOf U,
    r42TaperValueForcingOf U, r42BulkGradientForcingOf U,
    r42RimGradientForcingOf U]

private def r42ForcingCoefficient : Fin 5 → ℝ :=
  ![2^34 * epsilon, 2^38 * epsilon * (Certificate.invSqrtW : ℝ),
    2^19 * epsilon * (Certificate.invSqrtW : ℝ) / width, 2^35 / 2^51,
    2^15 * (Certificate.sqrtEpsDivW : ℝ)]

private theorem continuousAt_laplacian {F : Space → ℝ} {y : Space} (h : ContDiffAt ℝ 2 F y) :
    ContinuousAt (Δ F) y := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hF := h.continuousAt_iteratedFDeriv (k := 2) (by norm_num)
  have hP (i : Fin 3) : ContinuousAt (fun x ↦ iteratedFDeriv ℝ 2 F x ![e i,e i]) y :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ ![e i,e i]).continuous.continuousAt).comp hF
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [Fin.sum_univ_three]
  exact ((hP 0).add (hP 1)).add (hP 2)

private theorem r42ForcingComponent_continuousAt {U : Space → ℝ} {y : Space}
    (hPlate : ContDiffAt ℝ 3 (U) (r42Plate (r42Horizontal y))) (i : Fin 5) :
    ContinuousAt (r42ForcingComponent U i) y := by
  let A := r42Alpha U ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hA : ContDiffAt ℝ 2 A y := r42Alpha_ambient_contDiffAt hPlate
  have hχ : ContDiffAt ℝ 2 χ y := (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hB : ContDiffAt ℝ 2 r42B y := r42B_contDiff.contDiffAt
  have hdA (i : Fin 2) : ContinuousAt (fun x ↦ fderiv ℝ A x (e i.castSucc)) y :=
    (hA.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hdχ (i : Fin 2) : ContinuousAt (fun x ↦ fderiv ℝ χ x (e i.castSucc)) y :=
    (hχ.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hdB (i : Fin 2) : ContinuousAt (fun x ↦ fderiv ℝ r42B x (e i.castSucc)) y :=
    (hB.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  fin_cases i
  · exact (hχ.continuousAt.mul (continuousAt_laplacian hA)).mul hB.continuousAt
  · change ContinuousAt (r42MixedValueForcingOf U) y
    unfold r42MixedValueForcingOf
    simp only [Fin.sum_univ_two]
    exact (continuousAt_const.mul hB.continuousAt).mul
      (((hdA 0).mul (hdχ 0)).add ((hdA 1).mul (hdχ 1)))
  · exact (hA.continuousAt.mul (continuousAt_laplacian hχ)).mul hB.continuousAt
  · exact r42BulkGradientForcingOf_continuousAt hPlate
  · change ContinuousAt (r42RimGradientForcingOf U) y
    unfold r42RimGradientForcingOf
    simp only [Fin.sum_univ_two]
    exact (continuousAt_const.mul hA.continuousAt).mul
      (((hdχ 0).mul (hdB 0)).add ((hdχ 1).mul (hdB 1)))

private theorem r42BulkValueForcing_budget
    {U : Space → ℝ} {K : Set (Phase × ℝ)}
    (hKm : MeasurableSet K) (hKvol : volume K ≠ ⊤)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2)
    (hVol : volume.real K ≤ 1)
    (hA : ∀ w ∈ K, |(Δ (r42Alpha (U) ∘ r42Horizontal))
      (rellichCartesianPoint w)| ≤ (2 : ℝ)^31) :
    (∫ w in K, (r42BulkValueForcingOf U (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^34 * epsilon)^2 := by
  let F := fun w : Phase × ℝ ↦ (r42BulkValueForcingOf U (rellichCartesianPoint w))^2
  let C : ℝ := 2^34 * epsilon
  change (∫ w in K, F w) ≤ C^2
  by_cases hi : IntegrableOn F K
  · have hh : (∫ w in K, F w) ≤ ∫ _ : Phase × ℝ in K, C^2 := by
      apply setIntegral_mono_on hi (integrableOn_const hKvol) hKm
      intro w hw
      let y := rellichCartesianPoint w
      have hχ := cutoff_bounds (r42Horizontal y)
      have hb := scaledG_sub_height_bound (r42Horizontal y) (z := y 2)
        (hK w hw)
      have ha := hA w hw
      have hAbs : |r42BulkValueForcingOf U y| ≤ C := by
        unfold r42BulkValueForcingOf
        simp only [abs_mul, abs_of_nonneg hχ.1]
        calc
          _ ≤ (1 * 2^31) * (6 * epsilon) :=
            mul_le_mul (mul_le_mul hχ.2 ha (abs_nonneg _) (by norm_num)) hb
              (abs_nonneg _) (by norm_num)
          _ ≤ C := by dsimp [C]; linarith only [epsilon_pos.le]
      simpa only [F, sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) epsilon_pos.le)).2 hAbs
    rw [setIntegral_const, smul_eq_mul] at hh
    exact hh.trans (mul_le_of_le_one_left (sq_nonneg _) hVol)
  · rw [integral_undef hi]
    exact sq_nonneg _

/-- The full published squared (L^2) forcing budget, for the actual
normalized odd old potential and the actual tapered Fourier field. -/
theorem r42_comparison_forcing_budget_of_old {U : Space → ℝ}
    (hOld : HarmonicOnNhd U (ball 0 (74/100)))
    (hOldSmooth : ContDiffOn ℝ ∞ U (ball 0 (74/100)))
    (hA₁ : ∀ y, ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 → ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha U ∘ r42Horizontal) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30)
    (hA₀' : ∀ y, ‖r42Plate (r42Horizontal y)‖ ≤ 355/1000 →
      |r42Alpha U (r42Horizontal y)| ≤ 128)
    (hA₂ : ∀ y, ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 →
      |(Δ (r42Alpha U ∘ r42Horizontal)) y| ≤ (2:ℝ)^31)
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S)
    (hArea : volume.real S ≤ 1)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100)
    (hBall : ∀ w ∈ K, rellichCartesianPoint w ∈ ball 0 (74 / 100)) :
    (∫ w in K, ((Δ (r42ComparisonFieldOf U)) (rellichCartesianPoint w))^2) ≤
      (Certificate.forcing : ℝ)^2 := by
  let F := fun (i : Fin 5) (w : Phase × ℝ) ↦ r42ForcingComponent U i (rellichCartesianPoint w)
  let b := r42ForcingCoefficient
  have hb (i : Fin 5) : 0 < b i := by
    fin_cases i <;>
      norm_num [b, r42ForcingCoefficient, epsilon, width, Certificate.eps, Certificate.w,
        Certificate.invSqrtW, Certificate.sqrtEpsDivW]
  let X := { w | ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ (47 / 100 : ℝ) }
  let R := S ×ˢ Icc (-2*epsilon) M
  have hX : IsClosed X :=
    isClosed_le (r42Plate.continuous.comp
      (r42Horizontal.continuous.comp contDiff_r42CartesianPoint.continuous)).norm continuous_const
  have hR : IsCompact R := hS.prod isCompact_Icc
  have hSub : K ⊆ R := fun w hw ↦ ⟨hProj w hw, hK w hw⟩
  have hKvol : volume K ≠ ⊤ := measure_ne_top_of_subset hSub hR.measure_ne_top
  have hAt (w : Phase × ℝ) (hw : w ∈ X) :
      ContDiffAt ℝ 3 U (r42Plate (r42Horizontal (rellichCartesianPoint w))) := by
    let p := r42Plate (r42Horizontal (rellichCartesianPoint w))
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact (show ‖p‖ ≤ 47/100 from hw).trans_lt (by norm_num)
    exact ((hOldSmooth p hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  have hI (i : Fin 5) : IntegrableOn (fun w ↦ (F i w)^2) K := by
    have hc : ContinuousOn (fun w ↦ (F i w)^2) (R ∩ X) := by
      intro w hw
      exact (((r42ForcingComponent_continuousAt (hAt w hw.2) i).comp
        contDiff_r42CartesianPoint.continuous.continuousAt).pow 2).continuousWithinAt
    exact (hc.integrableOn_compact (hR.inter_right hX)).mono_set fun w hw ↦
      ⟨hSub hw, hRadius w hw⟩
  have hVol : volume.real K ≤ 1 := by
    let Z := S ×ˢ Icc (-2 * epsilon) M
    refine (measureReal_mono hSub hR.measure_ne_top).trans ?_
    change volume.real (S ×ˢ Icc (-2*epsilon) M) ≤ _
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le
      (by linarith only [hM, epsilon_pos.le])]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by linarith only [hMmax])).trans hArea
  have hA (w : Phase × ℝ) (hw : w ∈ K) (i : Fin 2) :
      |fderiv ℝ (r42Alpha U ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30 :=
    hA₁ _ (hRadius w hw) i
  have hA₀ (w : Phase × ℝ) (_ : w ∈ K) (hr : w.1 ∈ r42TaperRim) :
      |r42Alpha U (r42Horizontal (rellichCartesianPoint w))| ≤ 128 :=
    hA₀' _ (r42Plate_norm_le_of_taperRim hr)
  have hB (i : Fin 5) : (∫ w in K, (F i w)^2) ≤ (b i)^2 := by
    fin_cases i
    · exact r42BulkValueForcing_budget hKm hKvol (fun w hw ↦ (hK w hw).1) hVol (fun w hw ↦
        hA₂ _ (hRadius w hw))
    · exact r42_mixed_value_forcing_budget_of_old hM hMmax hKm hK (fun w hw _ i ↦ hA w hw i)
    · exact r42_taper_value_forcing_budget_of_old hM hMmax hKm hK hA₀
    · exact r42_bulk_gradient_forcing_budget_of_old hM hKm hK hS hProj hArea hA
    · exact r42_rim_gradient_forcing_budget_of_old hM hKm hK hA₀
  have heq (w : Phase × ℝ) (hw : w ∈ K) :
      (Δ (r42ComparisonFieldOf U)) (rellichCartesianPoint w) = ∑ i, F i w := by
    rw [laplacian_r42ComparisonFieldOf (hOld _ (hBall w hw)) (hAt w (hRadius w hw))]
    simp only [Fin.sum_univ_five, F, r42ForcingComponent]
    rfl
  have hs : (∑ i : Fin 5, b i) = (Certificate.forcing : ℝ) := by
    norm_num [Fin.sum_univ_five, b, r42ForcingCoefficient, Certificate.forcing,
      epsilon, width, Certificate.eps, Certificate.w, Certificate.invSqrtW, Certificate.sqrtEpsDivW]
  rw [← hs]
  calc
    _ = ∫ w in K, (∑ i, F i w)^2 := integral_congr_ae
      (ae_restrict_of_forall_mem hKm fun w hw ↦ congrArg (fun x : ℝ ↦ x^2) (heq w hw))
    _ ≤ _ := integral_sq_finite_le F b hb hI hB

theorem r42_actual_comparison_forcing_budget_on_window
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S)
    (hArea : volume.real S ≤ 1)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100)
    (hBall : ∀ w ∈ K, rellichCartesianPoint w ∈ ball 0 (74 / 100)) :
    (∫ w in K, ((Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w))^2) ≤
      (Certificate.forcing : ℝ)^2 := by
  obtain ⟨hH,hSmooth⟩ := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  refine r42_comparison_forcing_budget_of_old hH hSmooth
    (fun _ hy i ↦ r42Alpha_horizontal_derivative_bound hD hUpper hLower hCont ht hlam
      hOldGeometry hRight hy i)
    ?_
    (fun _ hy ↦ r42Alpha_laplacian_bound hD hUpper hLower hCont ht hlam hOldGeometry hRight hy)
    hM hMmax hKm hK hS hProj hArea hRadius hBall
  intro y hy
  obtain ⟨hLo,hHi⟩ := r42Alpha_bounds hD hUpper hLower hCont ht hlam hOldGeometry hRight hy
  rwa [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/16).trans hLo)]

theorem r42_actual_comparison_forcing_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S)
    (hArea : volume.real S ≤ 1)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100)
    (hBall : ∀ w ∈ K, rellichCartesianPoint w ∈ ball 0 (74 / 100)) :
    (∫ w in K, ((Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w))^2) ≤
      (Certificate.forcing : ℝ)^2 :=
  r42_actual_comparison_forcing_budget_on_window hD hUpper hLower hCont ht hlam hOldGeometry hRight
    hM hMmax hKm (fun w hw ↦ ⟨(profile_height_depth d _).1.trans (hK hw).2.1,
      (hK hw).2.2⟩) hS hProj hArea hRadius hBall

private theorem cartLaplacian_r42ComparisonField {D : Set Space} {o : Space} {w : Phase × ℝ}
    {t lam : ℝ} (hU : ContDiffAt ℝ 2 (r42OddOld D o t lam) (rellichCartesianPoint w))
    (hPlate : ContDiffAt ℝ 3 (r42OddOld D o t lam)
      (r42Plate (r42Horizontal (rellichCartesianPoint w)))) :
    cartLaplacian (r42ComparisonField D o t lam ∘ rellichCartesianPoint) w =
      (Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w) := by
  let y := rellichCartesianPoint w
  have hA := r42Alpha_ambient_contDiffAt hPlate
  have hχ : ContDiffAt ℝ 2 (cutoff ∘ r42Horizontal) y :=
    (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hC : ContDiffAt ℝ 2 (r42ComparisonField D o t lam) y :=
    hU.add ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
  have hxy : cartCoordinates y = w := cartCoordinates_rellichCartesianPoint w
  have hF : ContDiffAt ℝ 2 (r42ComparisonField D o t lam ∘ rellichCartesianPoint)
      (cartCoordinates y) := by
    rw [hxy]
    exact hC.comp w contDiff_r42CartesianPoint.contDiffAt
  have hcomp :
      (r42ComparisonField D o t lam ∘ rellichCartesianPoint) ∘ cartCoordinates =
        r42ComparisonField D o t lam := by
    funext x
    change r42ComparisonField D o t lam (rellichCartesianPoint (cartCoordinates x)) = _
    congr
    ext i
    fin_cases i <;> rfl
  calc
    _ = cartLaplacian (r42ComparisonField D o t lam ∘ rellichCartesianPoint) (cartCoordinates y) :=
      congrArg _ hxy.symm
    _ = _ := by rw [cartLaplacian_eq_laplacian_of_contDiffAt y hF, hcomp]

/-- The full published forcing budget in the Cartesian form consumed by
the tapered cap's Rellich trace theorem. -/
theorem r42_actual_cartesian_forcing_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S)
    (hArea : volume.real S ≤ 1)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100)
    (hBall : ∀ w ∈ K, rellichCartesianPoint w ∈ ball 0 (74 / 100)) :
    (∫ w in K, (cartLaplacian (r42ComparisonField D o t lam ∘ rellichCartesianPoint) w)^2) ≤
      (Certificate.forcing : ℝ)^2 := by
  obtain ⟨hU, hSmt⟩ := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  have heq (w : Phase × ℝ) (hw : w ∈ K) :
      cartLaplacian (r42ComparisonField D o t lam ∘ rellichCartesianPoint) w =
        (Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w) := by
    have hp : r42Plate (r42Horizontal (rellichCartesianPoint w)) ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact (hRadius w hw).trans_lt (by norm_num)
    exact cartLaplacian_r42ComparisonField (hU _ (hBall w hw)).1
      (((hSmt _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp))
  calc
    _ = ∫ w in K, ((Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w))^2 :=
      integral_congr_ae (ae_restrict_of_forall_mem hKm fun w hw ↦
        congrArg (fun x : ℝ ↦ x^2) (heq w hw))
    _ ≤ _ := r42_actual_comparison_forcing_budget hD hUpper hLower hCont ht hlam hOldGeometry hRight
      d hM hMmax hKm hK hS hProj hArea hRadius hBall

#print axioms laplacian_r42ComparisonField
#print axioms r42_actual_comparison_forcing_budget_on_window
#print axioms r42_actual_comparison_forcing_budget
#print axioms r42_actual_cartesian_forcing_budget

end

end ABG4.Periodic
