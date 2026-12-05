module

public import ABG4.RellichR42Coefficient

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Harmonic MeasureTheory Set
open ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

def r42OuterSquare : Set Phase :=
  Icc (-(core + width)) (core + width) ×ˢ Icc (-(core + width)) (core + width)

def r42OpenCore : Set Phase :=
  Ioo (-core) core ×ˢ Ioo (-core) core

/-- The actual transition rim of the product taper in its two Cartesian
horizontal coordinates. -/
def r42TaperRim : Set Phase := r42OuterSquare \ r42OpenCore

theorem isCompact_r42TaperRim : IsCompact r42TaperRim :=
  (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)

theorem volumeReal_r42TaperRim_le : volume.real r42TaperRim ≤ 3 * width := by
  have hU : r42OpenCore ⊆ r42OuterSquare := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1, width_pos], by linarith [hp.1.2, width_pos]⟩,
      ⟨by linarith [hp.2.1, width_pos], by linarith [hp.2.2, width_pos]⟩⟩
  rw [r42TaperRim, measureReal_sdiff hU (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top]
  simp only [r42OuterSquare, r42OpenCore, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by linarith [core_pos, width_pos] : -(core + width) ≤ core + width),
    Real.volume_real_Ioo_of_le (by linarith [core_pos] : -core ≤ core)]
  norm_num [width, core, Certificate.w, Certificate.a]

private theorem taper_eq_one_of_phase_mem_core {p : Phase} (hp : p ∈ r42OpenCore) :
    cutoff (rellichHorizontalPoint p) = 1 := by
  apply cutoff_eq_one
  · exact abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
  · exact abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩

private theorem taper_eq_zero_of_phase_notMem_outer {p : Phase} (hp : p ∉ r42OuterSquare) :
    cutoff (rellichHorizontalPoint p) = 0 := by
  apply cutoff_eq_zero
  by_contra h
  push Not at h
  exact hp ⟨⟨(abs_lt.mp h.1).1.le, (abs_lt.mp h.1).2.le⟩,
    ⟨(abs_lt.mp h.2).1.le, (abs_lt.mp h.2).2.le⟩⟩

theorem r42Taper_locally_const_off_rim {y : Space} (hy : (cartCoordinates y).1 ∉ r42TaperRim) :
    ∃ c : ℝ, (cutoff ∘ r42Horizontal) =ᶠ[𝓝 y] fun _ ↦ c := by
  let π : Space →L[ℝ] Phase := ContinuousLinearMap.fst ℝ Phase ℝ ∘L cartCoordinates
  by_cases h : π y ∈ r42OpenCore
  · refine ⟨1, ?_⟩
    filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).preimage π.continuous).mem_nhds h] with x hx
    exact taper_eq_one_of_phase_mem_core hx
  · have h' : π y ∉ r42OuterSquare := fun hx ↦ hy ⟨hx,h⟩
    refine ⟨0, ?_⟩
    filter_upwards [((isClosed_Icc.prod isClosed_Icc).isOpen_compl.preimage π.continuous).mem_nhds h'] with x hx
    exact taper_eq_zero_of_phase_notMem_outer hx

theorem r42Taper_fderiv_zero_off_rim {y : Space} (hy : (cartCoordinates y).1 ∉ r42TaperRim) :
    fderiv ℝ (cutoff ∘ r42Horizontal) y = 0 := by
  obtain ⟨c, hc⟩ := r42Taper_locally_const_off_rim hy
  rw [hc.fderiv_eq, fderiv_const_apply]

theorem r42Taper_horizontal_derivative_bound (y : Space) (i : Fin 2) :
    |fderiv ℝ (cutoff ∘ r42Horizontal) y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤
      (15/4) / width := by
  have hs := cutoff_contDiff.differentiable (by norm_num)
  rw [fderiv_comp y (hs _) r42Horizontal.differentiableAt, comp_apply,
    r42Horizontal.fderiv, ← Real.norm_eq_abs]
  have hBasis : r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hBasis]
  calc
    _ ≤ ‖fderiv ℝ cutoff (r42Horizontal y)‖ * ‖EuclideanSpace.basisFun (Fin 2) ℝ i‖ :=
      (fderiv ℝ cutoff (r42Horizontal y)).le_opNorm _
    _ ≤ _ := by
      rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i, mul_one]
      exact cutoff_fderiv_bound _

/-- The fifth forcing contribution, where the first derivative hits the
taper and the second one hits the actual scaled Fourier perturbation. -/
def r42RimGradientForcingOf (U : Space → ℝ) (y : Space) : ℝ :=
  let χ := cutoff ∘ r42Horizontal
  2 * r42Alpha U (r42Horizontal y) *
    ∑ i : Fin 2,
      fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
        fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

def r42RimGradientForcing (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  let χ := cutoff ∘ r42Horizontal
  2 * r42Alpha (r42OddOld D o t lam) (r42Horizontal y) *
    ∑ i : Fin 2,
      fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
        fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

theorem r42_rim_gradient_forcing_budget_of_old
    {U : Space → ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hAlpha : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha U (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42RimGradientForcingOf U (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^15 * (Certificate.sqrtEpsDivW : ℝ))^2 := by
  let F := fun w : Phase × ℝ ↦ (r42RimGradientForcingOf U (rellichCartesianPoint w))^2
  let P := K ∩ Prod.fst ⁻¹' r42TaperRim
  let q := fun w : Phase × ℝ ↦ Real.exp (-2 * (w.2 / epsilon + 2))
  let C : ℝ := (17280 / width)^2
  have hPm : MeasurableSet P := hKm.inter (isCompact_r42TaperRim.measurableSet.preimage measurable_fst)
  have hPC : ∀ w ∈ P, -2*epsilon ≤ w.2 ∧ w.2 ≤ M :=
    fun w hp ↦ hK w hp.1
  have heq : (∫ w in P, F w) = ∫ w in K, F w := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm (show P ⊆ K from inter_subset_left)
    intro w hw
    have hOff : (cartCoordinates (rellichCartesianPoint w)).1 ∉ r42TaperRim := by
      rw [cartCoordinates_rellichCartesianPoint]
      exact fun hr ↦ hw.2 ⟨hw.1, hr⟩
    simp [F, r42RimGradientForcingOf, r42Taper_fderiv_zero_off_rim hOff]
  have hInt : IntegrableOn q P := by
    have hqc : Continuous q := by dsimp [q]; fun_prop (disch := exact epsilon_pos.ne')
    exact (hqc.continuousOn.integrableOn_compact (isCompact_r42TaperRim.prod
      (isCompact_Icc : IsCompact (Icc (-2*epsilon) M)))).mono_set
        (fun w hw ↦ ⟨hw.2, hPC w hw⟩)
  have hPoint (w : Phase × ℝ) (hw : w ∈ P) : F w ≤ C * q w := by
    let y := rellichCartesianPoint w
    let e := Real.exp (-(w.2 / epsilon + 2))
    let B := (15/4)/width * (9 * e)
    have he : 0 ≤ e := Real.exp_nonneg _
    have hB : 0 ≤ B := mul_nonneg (div_nonneg (by norm_num) width_pos.le) (by positivity)
    have hA := hAlpha w hw.1 hw.2
    have hp (i : Fin 2) :
        |fderiv ℝ (cutoff ∘ r42Horizontal) y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
          fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ B := by
      have hz : -2 * epsilon ≤ y 2 :=
        (hPC w hw).1
      rw [abs_mul]
      exact mul_le_mul (r42Taper_horizontal_derivative_bound y i)
        (r42B_horizontal_derivative_bound y hz i) (abs_nonneg _)
        (div_nonneg (by norm_num) width_pos.le)
    have hAbs : |r42RimGradientForcingOf U y| ≤ (17280 / width) * e := by
      unfold r42RimGradientForcingOf
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_two]
      calc
        _ ≤ (2 * 128) * (B + B) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
          · exact (abs_add_le _ _).trans (add_le_add (hp 0) (hp 1))
          · exact abs_nonneg _
          · norm_num
        _ = _ := by dsimp [B]; ring
    have hsq : F w ≤ ((17280 / width) * e)^2 := by
      simpa only [sq_abs, F] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (div_nonneg (by norm_num) width_pos.le) he)).2 hAbs
    have heq' : e^2 = q w := by
      dsimp [e, q]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    exact hsq.trans_eq (by rw [mul_pow, heq'])
  have hbound : (∫ w in P, F w) ≤ C * (volume.real r42TaperRim * (epsilon/2)) := by
    by_cases hi : IntegrableOn F P
    · have hm : (∫ w in P, F w) ≤ ∫ w in P, C * q w :=
        integral_mono_ae hi (hInt.const_mul C) (ae_restrict_of_forall_mem hPm hPoint)
      rw [integral_const_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left
        (r42_window_decay_budget hM hPC isCompact_r42TaperRim (fun w hw ↦ hw.2)) (sq_nonneg _))
    · rw [integral_undef hi]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg epsilon_pos.le (by norm_num)))
  change (∫ w in K, F w) ≤ _
  rw [← heq]
  exact hbound.trans (calc
    _ ≤ C * (3 * width * (epsilon/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right volumeReal_r42TaperRim_le
        (div_nonneg epsilon_pos.le (by norm_num))) (sq_nonneg _)
    _ ≤ _ := by norm_num [C, width, epsilon, Certificate.w, Certificate.eps, Certificate.sqrtEpsDivW])

theorem r42_rim_gradient_forcing_budget_on_window
    {D : Set Space} {o : Space} {t lam : ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hAlpha : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha (r42OddOld D o t lam) (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42RimGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^15 * (Certificate.sqrtEpsDivW : ℝ))^2 :=
  r42_rim_gradient_forcing_budget_of_old (U := r42OddOld D o t lam) hM hKm hK hAlpha

theorem r42_rim_gradient_forcing_budget
    {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    (hAlpha : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha (r42OddOld D o t lam) (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42RimGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^15 * (Certificate.sqrtEpsDivW : ℝ))^2 :=
  r42_rim_gradient_forcing_budget_on_window hM hKm (fun w hw ↦
    ⟨(profile_height_depth d _).1.trans (hK hw).2.1, (hK hw).2.2⟩) hAlpha

theorem r42Plate_norm_le_of_taperRim {w : Phase × ℝ} (hw : w.1 ∈ r42TaperRim) :
    ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ (355/1000 : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 355/1000)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hcoord (i : Fin 3) :
      (r42Plate (r42Horizontal (rellichCartesianPoint w))) i = ![w.1.1, w.1.2, (0:ℝ)] i := by
    fin_cases i <;> rfl
  simp only [hcoord]
  change w.1.1^2 + w.1.2^2 + (0:ℝ)^2 ≤ _
  norm_num only [zero_pow, Nat.succ_ne_zero, not_false_eq_true, add_zero]
  have hC : 0 ≤ core + width := add_nonneg core_pos.le width_pos.le
  have hx := (sq_le_sq₀ (abs_nonneg w.1.1) hC).2 (abs_le.mpr ⟨hw.1.1.1, hw.1.1.2⟩)
  have hy := (sq_le_sq₀ (abs_nonneg w.1.2) hC).2 (abs_le.mpr ⟨hw.1.2.1, hw.1.2.2⟩)
  rw [sq_abs] at hx hy
  exact (add_le_add hx hy).trans (by norm_num [core, width, Certificate.a, Certificate.w])

/-- The fifth numerical term for the actual normalized site correction. -/
theorem r42_actual_rim_gradient_forcing_budget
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
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M) :
    (∫ w in K, (r42RimGradientForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^15 * (Certificate.sqrtEpsDivW : ℝ))^2 := by
  apply r42_rim_gradient_forcing_budget d hM hKm hK
  intro w _ hw
  have hh := r42Alpha_bounds hD hUpper hLower hCont ht hlam hOldGeometry hRight
    (r42Plate_norm_le_of_taperRim hw)
  exact (abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/16).trans hh.1)).symm ▸ hh.2

#print axioms volumeReal_r42TaperRim_le
#print axioms r42Taper_locally_const_off_rim
#print axioms r42Taper_horizontal_derivative_bound
#print axioms r42_rim_gradient_forcing_budget
#print axioms r42_actual_rim_gradient_forcing_budget

end

end ABG4.Periodic
