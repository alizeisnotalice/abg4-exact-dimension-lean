module

public import ABG4.RellichR42TaperLaplacian

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Harmonic MeasureTheory Set
open scoped ContDiff Laplacian

noncomputable section

private theorem r42B_value_on_window {w : Phase × ℝ} (hw : -2*epsilon ≤ w.2) :
    |r42B (rellichCartesianPoint w)| ≤ 6 * epsilon :=
  scaledG_sub_height_bound _ hw

private theorem r42_rim_volume_on_window
    {M : ℝ}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) {K : Set (Phase × ℝ)}
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M) :
    let P := K ∩ Prod.fst ⁻¹' r42TaperRim
    volume P ≠ ⊤ ∧ volume.real P ≤ 3 * width := by
  let P := K ∩ Prod.fst ⁻¹' r42TaperRim
  let Z := r42TaperRim ×ˢ Icc (-2*epsilon) M
  have ha : -2*epsilon ≤ M := by linarith only [epsilon_pos.le, hM]
  have hP : P ⊆ Z := by
    intro w hw
    exact ⟨hw.2, hK w hw.1⟩
  have hZ := (isCompact_r42TaperRim.prod (isCompact_Icc :
    IsCompact (Icc (-2*epsilon) M))).measure_ne_top (μ := (volume : Measure (Phase × ℝ)))
  refine ⟨measure_ne_top_of_subset hP hZ, (measureReal_mono hP hZ).trans ?_⟩
  dsimp only [Z]
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le ha]
  exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (by linarith only [hMmax])).trans
    volumeReal_r42TaperRim_le

private theorem integral_sq_le_const_sq_mul_rim_volume_on_window
    {M : ℝ}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) {K : Set (Phase × ℝ)}
    (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    {F : Phase × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hZero : ∀ w ∈ K, w.1 ∉ r42TaperRim → F w = 0)
    (hBound : ∀ w ∈ K, w.1 ∈ r42TaperRim → |F w| ≤ B) :
    (∫ w in K, (F w)^2) ≤ B^2 * (3 * width) := by
  let P := K ∩ Prod.fst ⁻¹' r42TaperRim
  have hPm : MeasurableSet P := hKm.inter (isCompact_r42TaperRim.measurableSet.preimage measurable_fst)
  have hIntEq : (∫ w in K, (F w)^2) = ∫ w in P, (F w)^2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm (show P ⊆ K from inter_subset_left)
    intro w hw
    rw [hZero w hw.1 (fun hr ↦ hw.2 ⟨hw.1,hr⟩)]
    norm_num
  obtain ⟨hFin, hA⟩ := r42_rim_volume_on_window hM hMmax hK
  rw [hIntEq]
  change (∫ w in P, (F w)^2) ≤ _
  by_cases hi : IntegrableOn (fun w ↦ (F w)^2) P
  · have hFc : IntegrableOn (fun _ : Phase × ℝ ↦ B^2) P :=
      integrableOn_const hFin
    have hmono : (∫ w in P, (F w)^2) ≤ ∫ _ in P, B^2 :=
      setIntegral_mono_on hi hFc hPm (fun w hw ↦ by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 (hBound w hw.1 hw.2))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
  · rw [integral_undef hi]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) width_pos.le)

/-- The mixed term of the Laplacian of the actual tapered old coefficient. -/
def r42MixedValueForcingOf (U : Space → ℝ) (y : Space) : ℝ :=
  let A := r42Alpha U ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  2 * r42B y * ∑ i : Fin 2,
    fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
      fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

def r42MixedValueForcing (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  let A := r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal
  let χ := cutoff ∘ r42Horizontal
  2 * r42B y * ∑ i : Fin 2,
    fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
      fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)

/-- The pure taper Laplacian times the actual old normal coefficient and
the bounded periodic perturbation. -/
def r42TaperValueForcingOf (U : Space → ℝ) (y : Space) : ℝ :=
  r42Alpha U (r42Horizontal y) *
    (Δ (cutoff ∘ r42Horizontal)) y * r42B y

def r42TaperValueForcing (D : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  r42Alpha (r42OddOld D o t lam) (r42Horizontal y) *
    (Δ (cutoff ∘ r42Horizontal)) y * r42B y

theorem r42_mixed_value_forcing_budget_of_old
    {U : Space → ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim → ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha U ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42MixedValueForcingOf U (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^38 * epsilon * (Certificate.invSqrtW : ℝ))^2 := by
  let C : ℝ := 90 * 2^30 * epsilon / width
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) epsilon_pos.le) width_pos.le
  have hh := integral_sq_le_const_sq_mul_rim_volume_on_window hM hMmax hKm hK
    (F := fun w ↦ r42MixedValueForcingOf U (rellichCartesianPoint w)) hC
    (fun w _ hw ↦ by
      have hOff : (cartCoordinates (rellichCartesianPoint w)).1 ∉ r42TaperRim := by
        rw [cartCoordinates_rellichCartesianPoint]
        exact hw
      simp [r42MixedValueForcingOf, r42Taper_fderiv_zero_off_rim hOff])
    (fun w hw hr ↦ by
      let y := rellichCartesianPoint w
      let B : ℝ := 2^30 * ((15/4)/width)
      have hb (i : Fin 2) :
          |fderiv ℝ (r42Alpha U ∘ r42Horizontal)
              y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
            fderiv ℝ (cutoff ∘ r42Horizontal) y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ B := by
        rw [abs_mul]
        exact mul_le_mul (hA w hw hr i) (r42Taper_horizontal_derivative_bound y i) (abs_nonneg _) (by norm_num)
      unfold r42MixedValueForcingOf
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_two]
      calc
        _ ≤ (2 * (6 * epsilon)) * (B + B) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (r42B_value_on_window (hK w hw).1) (by norm_num))
          · exact (abs_add_le _ _).trans (add_le_add (hb 0) (hb 1))
          · exact abs_nonneg _
          · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) epsilon_pos.le)
        _ = _ := by dsimp [C, B]; ring)
  exact hh.trans (by norm_num [C, width, epsilon, Certificate.w, Certificate.eps, Certificate.invSqrtW])
theorem r42_mixed_value_forcing_budget_on_window
    {D : Set Space} {o : Space} {t lam : ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim → ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42MixedValueForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^38 * epsilon * (Certificate.invSqrtW : ℝ))^2 :=
  r42_mixed_value_forcing_budget_of_old (U := r42OddOld D o t lam) hM hMmax hKm hK hA

theorem r42_mixed_value_forcing_budget
    {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim → ∀ i : Fin 2,
      |fderiv ℝ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)
        (rellichCartesianPoint w) (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30) :
    (∫ w in K, (r42MixedValueForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^38 * epsilon * (Certificate.invSqrtW : ℝ))^2 :=
  r42_mixed_value_forcing_budget_on_window hM hMmax hKm
    (fun w hw ↦ ⟨(profile_height_depth d _).1.trans (hK hw).2.1, (hK hw).2.2⟩) hA


theorem r42_taper_value_forcing_budget_of_old
    {U : Space → ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha U (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42TaperValueForcingOf U (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^19 * epsilon * (Certificate.invSqrtW : ℝ) / width)^2 := by
  let C : ℝ := 23040 * epsilon / width^2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) epsilon_pos.le) (sq_nonneg _)
  have hh := integral_sq_le_const_sq_mul_rim_volume_on_window hM hMmax hKm hK
    (F := fun w ↦ r42TaperValueForcingOf U (rellichCartesianPoint w)) hC
    (fun w _ hw ↦ by
      have hOff : (cartCoordinates (rellichCartesianPoint w)).1 ∉ r42TaperRim := by
        rw [cartCoordinates_rellichCartesianPoint]
        exact hw
      simp [r42TaperValueForcingOf, r42Taper_laplacian_zero_off_rim hOff])
    (fun w hw hr ↦ by
      unfold r42TaperValueForcingOf
      simp only [abs_mul]
      calc
        _ ≤ (128 * (30/width^2)) * (6 * epsilon) := by
          exact mul_le_mul (mul_le_mul (hA w hw hr)
            (r42Taper_laplacian_bound _) (abs_nonneg _) (by norm_num))
            (r42B_value_on_window (hK w hw).1) (abs_nonneg _)
            (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _)))
        _ = _ := by dsimp [C]; ring)
  exact hh.trans (by norm_num [C, width, epsilon, Certificate.w, Certificate.eps, Certificate.invSqrtW])

theorem r42_taper_value_forcing_budget_on_window
    {D : Set Space} {o : Space} {t lam : ℝ}
    {M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, -2*epsilon ≤ w.2 ∧ w.2 ≤ M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha (r42OddOld D o t lam) (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42TaperValueForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^19 * epsilon * (Certificate.invSqrtW : ℝ) / width)^2 :=
  r42_taper_value_forcing_budget_of_old (U := r42OddOld D o t lam) hM hMmax hKm hK hA

theorem r42_taper_value_forcing_budget
    {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {K : Set (Phase × ℝ)}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1) (hKm : MeasurableSet K)
    (hK : K ⊆ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M)
    (hA : ∀ w ∈ K, w.1 ∈ r42TaperRim →
      |r42Alpha (r42OddOld D o t lam) (r42Horizontal (rellichCartesianPoint w))| ≤ 128) :
    (∫ w in K, (r42TaperValueForcing D o t lam (rellichCartesianPoint w))^2) ≤
      ((2 : ℝ)^19 * epsilon * (Certificate.invSqrtW : ℝ) / width)^2 :=
  r42_taper_value_forcing_budget_on_window hM hMmax hKm
    (fun w hw ↦ ⟨(profile_height_depth d _).1.trans (hK hw).2.1, (hK hw).2.2⟩) hA

#print axioms r42_mixed_value_forcing_budget
#print axioms r42_taper_value_forcing_budget

end

end ABG4.Periodic
