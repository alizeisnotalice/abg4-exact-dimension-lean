module

public import ABG4.RellichR42Comparison
public import ABG4.RellichR42FourierDecay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Harmonic MeasureTheory Set
open scoped ContDiff Laplacian Interval

noncomputable section

private theorem rellichCartesianPoint_height (w : Phase × ℝ) :
    rellichCartesianPoint w 2 = w.2 := rfl

/-- The exponential factor left after the horizontal Fourier differentiation
has squared vertical integral at most half the spatial scale. -/
theorem r42_vertical_decay_budget {M : ℝ} (hM : -2 * epsilon ≤ M) :
    (∫ z in Icc (-2 * epsilon) M, Real.exp (-2 * (z / epsilon + 2))) ≤ epsilon / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM]
  let a := -2 * epsilon
  let c := (-2 : ℝ) / epsilon
  have hc : c ≠ 0 := div_ne_zero (by norm_num) epsilon_pos.ne'
  change (∫ z in a..M, Real.exp (-2 * (z / epsilon + 2))) ≤ epsilon / 2
  have he (z : ℝ) : -2 * (z / epsilon + 2) = c * z + (-4) := by
    dsimp [c]
    ring
  simp only [he]
  rw [intervalIntegral.integral_comp_mul_left (f := fun z : ℝ ↦ Real.exp (z + (-4))) hc,
    intervalIntegral.integral_comp_add_right, integral_exp, smul_eq_mul]
  have ha : c * a + -4 = 0 := by
    dsimp [a, c]
    field_simp [epsilon_pos.ne']
    ring
  have hc' : c⁻¹ = -(epsilon / 2) := by
    dsimp [c]
    field_simp [epsilon_pos.ne']
  rw [ha, Real.exp_zero, hc']
  nlinarith only [mul_nonneg epsilon_pos.le (Real.exp_nonneg (c * M + -4))]

/-- Integrating over any portion of the actual rounded cap preserves the
vertically integrated Fourier decay, with the actual projected area as factor. -/
theorem r42_window_decay_budget
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S) :
    (∫ w in K, Real.exp (-2 * (w.2 / epsilon + 2))) ≤ volume.real S * (epsilon / 2) := by
  let a := -2 * epsilon
  let q := fun z : ℝ ↦ Real.exp (-2 * (z / epsilon + 2))
  have haM : a ≤ M := by dsimp [a]; linarith only [epsilon_pos.le, hM]
  have hSub : K ⊆ S ×ˢ Icc a M := fun w hw ↦ ⟨hProj w hw, hK w hw⟩
  have hc : Continuous (fun w : Phase × ℝ ↦ q w.2) := by
    dsimp [q]
    fun_prop (disch := exact epsilon_pos.ne')
  have hInt : IntegrableOn (fun w : Phase × ℝ ↦ q w.2) (S ×ˢ Icc a M) volume :=
    hc.continuousOn.integrableOn_compact (hS.prod (isCompact_Icc : IsCompact (Icc a M)))
  calc
    _ ≤ ∫ w in S ×ˢ Icc a M, q w.2 :=
      setIntegral_mono_set hInt (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hSub h)
    _ = volume.real S * (∫ z in Icc a M, q z) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      have h := setIntegral_prod_mul (μ := (volume : Measure Phase)) (ν := (volume : Measure ℝ))
        (fun _ : Phase ↦ (1 : ℝ)) q S (Icc a M)
      simpa only [one_mul, integral_const, MeasureTheory.measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one] using h
    _ ≤ _ := mul_le_mul_of_nonneg_left (r42_vertical_decay_budget haM) ENNReal.toReal_nonneg

theorem r42_taperedCap_decay_budget
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S) :
    (∫ w in K, Real.exp (-2 * (w.2 / epsilon + 2))) ≤ volume.real S * (epsilon / 2) :=
  r42_window_decay_budget hM (fun w hw ↦
    ⟨(profile_height_depth d _).1.trans (hK hw).2.1, (hK hw).2.2⟩) hS hProj

/-- The third-dimensional forcing contribution in which the derivative hits
the old normal coefficient and the Fourier perturbation, with the taper
undifferentiated. This is the fourth term of the published forcing budget. -/
def r42BulkGradientForcingOf (U : Space → ℝ) (y : Space) : ℝ :=
  let A := r42Alpha U ∘ r42Horizontal
  2 * cutoff (r42Horizontal y) *
    ∑ i : Fin 2,
      fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
      fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

def r42BulkGradientForcing (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  let A := r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal
  2 * cutoff (r42Horizontal y) *
    ∑ i : Fin 2,
      fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
      fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

theorem r42_bulk_gradient_forcing_budget_of_old
    {U : Space → ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S) (hArea : volume.real S ≤ 1)
    (hA : ∀ w ∈ K, ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha U ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42BulkGradientForcingOf U (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^35 / 2^51)^2 := by
  let F := fun w : Phase × ℝ ↦ (r42BulkGradientForcingOf U (rellichCartesianPoint w))^2
  let q := fun w : Phase × ℝ ↦ Real.exp (-2 * (w.2 / epsilon + 2))
  let C : ℝ := (36 * 2^30)^2
  have hInt : IntegrableOn q K := by
    have hqc : Continuous q := by dsimp [q]; fun_prop (disch := exact epsilon_pos.ne')
    exact (hqc.continuousOn.integrableOn_compact (hS.prod
      (isCompact_Icc : IsCompact (Icc (-2*epsilon) M)))).mono_set
        (fun w hw ↦ ⟨hProj w hw, hK w hw⟩)
  have hPoint (w : Phase × ℝ) (hw : w ∈ K) : F w ≤ C * q w := by
    let y := rellichCartesianPoint w
    let e := Real.exp (-(w.2 / epsilon + 2))
    let B := 2^30 * (9 * e)
    have he : 0 ≤ e := Real.exp_nonneg _
    have hb (i : Fin 2) :
        |fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ 9 * e := by
      have hz : -2 * epsilon ≤ y 2 :=
        (hK w hw).1
      exact r42B_horizontal_derivative_bound y hz i
    have hp (i : Fin 2) :
        |fderiv ℝ (r42Alpha U ∘ r42Horizontal) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
          fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ B := by
      rw [abs_mul]
      exact mul_le_mul (hA w hw i) (hb i) (abs_nonneg _) (by norm_num)
    have hχ := cutoff_bounds (r42Horizontal y)
    have hAbs : |r42BulkGradientForcingOf U y| ≤ (36 * 2^30) * e := by
      unfold r42BulkGradientForcingOf
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hχ.1]
      calc
        _ ≤ 2 * (B + B) := by
          rw [Fin.sum_univ_two, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans ?_
          exact (abs_add_le _ _).trans (add_le_add (hp 0) (hp 1))
        _ = _ := by dsimp [B]; ring
    have hsq : F w ≤ ((36 * 2^30) * e)^2 := by
      simpa only [sq_abs, F] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) he)).2 hAbs
    have heq : e^2 = q w := by
      dsimp [e, q]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact hsq.trans_eq (by rw [mul_pow, heq])
  have hbound : (∫ w in K, F w) ≤ C * (volume.real S * (epsilon/2)) := by
    by_cases hi : IntegrableOn F K
    · have hm : (∫ w in K, F w) ≤ ∫ w in K, C * q w := by
        apply integral_mono_ae hi (hInt.const_mul C)
        exact (ae_restrict_of_forall_mem hKm (fun w hw => hPoint w hw))
      rw [integral_const_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left
        (r42_window_decay_budget hM hK hS hProj) (sq_nonneg _))
    · rw [integral_undef hi]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (div_nonneg epsilon_pos.le (by norm_num)))
  exact hbound.trans (calc
    _ ≤ C * (1 * (epsilon/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hArea (div_nonneg epsilon_pos.le (by norm_num))) (sq_nonneg _)
    _ ≤ _ := by norm_num [C, epsilon, Certificate.eps])

theorem r42_bulk_gradient_forcing_budget_on_window
    {D : Set Space} {o : Space} {t lam : ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S) (hArea : volume.real S ≤ 1)
    (hA : ∀ w ∈ K, ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42BulkGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^35 / 2^51)^2 :=
  r42_bulk_gradient_forcing_budget_of_old (U := r42OddOld D o t lam) hM hKm hK hS hProj hArea hA

theorem r42_bulk_gradient_forcing_budget
    {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S) (hArea : volume.real S ≤ 1)
    (hA : ∀ w ∈ K, ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42BulkGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^35 / 2^51)^2 :=
  r42_bulk_gradient_forcing_budget_on_window hM hKm (fun w hw ↦
    ⟨(profile_height_depth d _).1.trans (hK hw).2.1, (hK hw).2.2⟩) hS hProj hArea hA

/-- Discharge the fourth numerical forcing coefficient for the actual
normalized pre-site potential and the actual scaled tapered comparison. -/
theorem r42_actual_bulk_gradient_forcing_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < ReflectedKernel.plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    {S : Set Phase} (hS : IsCompact S) (hProj : ∀ w ∈ K, w.1 ∈ S)
    (hArea : volume.real S ≤ 1)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100) :
    (∫ w in K, (r42BulkGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^35 / 2^51)^2 :=
  r42_bulk_gradient_forcing_budget d hM hKm hK hS hProj hArea
    (fun w hw i ↦ r42Alpha_horizontal_derivative_bound hD hUpper hLower hCont ht hlam
      hOldGeometry hRight (hRadius w hw) i)

#print axioms r42_vertical_decay_budget
#print axioms r42_taperedCap_decay_budget
#print axioms r42_bulk_gradient_forcing_budget
#print axioms r42_actual_bulk_gradient_forcing_budget

end

end ABG4.Periodic
