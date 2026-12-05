module

public import ABG4.RellichR42ProfileArea
public import ABG4.RellichR42NearFlat

@[expose] public section

namespace ABG4.Periodic

open Filter Function Harmonic MeasureTheory PhysicalEntropyNear PhysicalStage Set
open scoped ENNReal

noncomputable section

private theorem r42_rim_projected_area {A : Set Phase} (hA : A ⊆ r42MarkedRim) :
    volume A ≤ ENNReal.ofReal (Certificate.rim : ℝ) := by
  refine (measure_mono hA).trans ?_
  rw [volume_r42MarkedRim]
  exact volume_r42ProjectedRim_le.trans (ENNReal.ofReal_le_ofReal (by
    norm_num [Certificate.rim,Certificate.w]))

private theorem measureReal_univ_le_of_le_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ} (hr : 0 ≤ r) (h : μ univ ≤ ENNReal.ofReal r) : μ.real univ ≤ r := by
  rw [measureReal_def,← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem r42_integrable_weight_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J f : X → ℝ} (hJm : Measurable J) (hJ : ∀ᵐ x ∂μ, 0 ≤ J x ∧ J x ≤ 2)
    (hf : Integrable f μ) :
    Integrable (fun x ↦ J x * f x) μ := by
  refine (hf.norm.const_mul 2).mono' (hJm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hJ] with x hx
  rw [norm_mul,Real.norm_eq_abs (J x),abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)

private theorem r42_weighted_square_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J q : X → ℝ} (hJm : Measurable J) (hJ : ∀ᵐ x ∂μ, 0 ≤ J x ∧ J x ≤ 2)
    (hq : Integrable (fun x ↦ (q x)^2) μ) :
    (∫ x, J x*(q x)^2 ∂μ) ≤ 2*(∫ x, (q x)^2 ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono_ae (r42_integrable_weight_mul hJm hJ hq) (hq.const_mul 2)
    (hJ.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _))

theorem ae_r42_marked_jacobian_le (P : CapProfile) (h : LipschitzWith 1 P.height)
    (s : Phase) (A : Set Phase) :
    ∀ᵐ p ∂volume.restrict A,
      0 ≤ rellichGraphJacobian
        ((r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint) p ∧
      rellichGraphJacobian
        ((r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint) p ≤ 2 := by
  filter_upwards [ae_restrict_of_ae (ae_r42MarkedJacobian P s)] with p hp
  rw [hp]
  exact ⟨Real.sqrt_nonneg _,r42ProfileJacobian_le P h _⟩

theorem r42_marked_surface_area_le (P : CapProfile) (h : LipschitzWith 1 P.height)
    {A : Set Phase} (hA : A ⊆ r42MarkedRim) :
    μHE[2] ((r42ProfileGraph P ∘ r42MarkedHorizontal r42MarkedShift) '' A) ≤
      ENNReal.ofReal (Certificate.rim : ℝ) := by
  rw [Set.image_comp]
  apply r42_profile_rim_surface_area_le P h
  apply image_mono
  rintro x ⟨p,hp,rfl⟩
  exact hA hp

/-- On the actual rounded marked rim, the first two true surface moments
follow from the certified projected Rellich trace of the post-site density. -/
theorem r42_new_rim_mass_and_moment (P : CapProfile) (h : LipschitzWith 1 P.height)
    {A : Set Phase} (hA : MeasurableSet A) (hARim : A ⊆ r42MarkedRim)
    {f : Space → ℝ} {model : Phase → ℝ} :
    let F := r42ProfileGraph P ∘ r42MarkedHorizontal r42MarkedShift
    let q := f ∘ F
    let σ := (μHE[2] : Measure Space).restrict (F '' A)
    IntegrableOn q A →
    IntegrableOn (fun p ↦ (q p)^2) A →
    IntegrableOn (fun p ↦ q p-model p) A →
    IntegrableOn (fun p ↦ (q p-model p)^2) A →
    (∀ᵐ p ∂volume.restrict A, model p ≤ 2048) →
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 →
    (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 →
    σ.real univ ≤ (Certificate.rim:ℝ) ∧
      Integrable f σ ∧ Integrable (fun y ↦ (f y)^2) σ ∧
      (∫ y, f y ∂σ) ≤ (Certificate.newRim:ℝ) ∧
      (∫ y, (f y)^2 ∂σ) ≤ (2:ℝ)^26 := by
  intro F q σ hq hq2 hErr hErr2 hModel hTrace hqMoment
  let J := rellichGraphJacobian
    ((r42TranslatedProfile P (rellichHorizontalPoint r42MarkedShift)).height ∘ rellichHorizontalPoint)
  let μ := volume.restrict A
  have hArea : μ univ ≤ ENNReal.ofReal (Certificate.rim:ℝ) := by
    change volume.restrict A univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact r42_rim_projected_area hARim
  let : IsFiniteMeasure μ := ⟨hArea.trans_lt ENNReal.ofReal_lt_top⟩
  have hRim₀ : 0 ≤ (Certificate.rim:ℝ) := by norm_num [Certificate.rim,Certificate.w]
  have hJ := ae_r42_marked_jacobian_le P h r42MarkedShift A
  have hJM : Measurable J := measurable_rellichGraphJacobian _
  have hqW := r42_integrable_weight_mul hJM hJ hq
  have hq2W := r42_integrable_weight_mul hJM hJ hq2
  have hMassId := r42_marked_profile_integral P h r42MarkedShift hA f
  have hMomentId := r42_marked_profile_integral P h r42MarkedShift hA (fun y ↦ (f y)^2)
  have hf : Integrable f σ :=
    (r42_marked_profile_integrable_iff P h r42MarkedShift hA f).mpr hqW
  have hf2 : Integrable (fun y ↦ (f y)^2) σ :=
    (r42_marked_profile_integrable_iff P h r42MarkedShift hA (fun y ↦ (f y)^2)).mpr hq2W
  have hσArea : σ univ ≤ ENNReal.ofReal (Certificate.rim:ℝ) := by
    change (μHE[2] : Measure Space).restrict (F '' A) univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact r42_marked_surface_area_le P h hARim
  have hMass := certified_new_rim_mass hMassId hqW hErr hErr2 hJ hModel
    (measureReal_univ_le_of_le_ofReal hRim₀ hArea) hTrace
  have hMoment := r42_weighted_square_integral_le hJM hJ hq2
  refine ⟨measureReal_univ_le_of_le_ofReal hRim₀ hσArea,hf,hf2,hMass,?_⟩
  change (∫ y in F '' A, (f y)^2 ∂(μHE[2])) ≤ _
  rw [hMomentId]
  have hb := mul_le_mul_of_nonneg_left hqMoment (by norm_num : (0:ℝ) ≤ 2)
  exact hMoment.trans (hb.trans_eq (by norm_num))

/-- The certified absolute entropy bounds for the removed and replacement
rims with true surface area. The new moments are obtained by projection,
whereas the removed flat face uses its pointwise flux upper bound. -/
theorem r42_rim_entropies_of_actual_trace
    (P : CapProfile) (h : LipschitzWith 1 P.height)
    {A B : Set Phase} (hA : MeasurableSet A) (hARim : A ⊆ r42MarkedRim)
    (hBRim : B ⊆ r42MarkedRim) {old new : Space → ℝ} {model : Phase → ℝ} :
    let F := r42ProfileGraph P ∘ r42MarkedHorizontal r42MarkedShift
    let F₀ := r42ProfileGraph CapProfile.flat ∘ r42MarkedHorizontal r42MarkedShift
    let q := new ∘ F
    let σ := (μHE[2] : Measure Space).restrict (F '' A)
    let σ₀ := (μHE[2] : Measure Space).restrict (F₀ '' B)
    AEStronglyMeasurable old σ₀ →
    (∀ᵐ y ∂σ₀, 0 ≤ old y ∧ old y ≤ 128) →
    (0 ≤ᵐ[σ] new) →
    IntegrableOn q A →
    IntegrableOn (fun p ↦ (q p)^2) A →
    IntegrableOn (fun p ↦ q p-model p) A →
    IntegrableOn (fun p ↦ (q p-model p)^2) A →
    (∀ᵐ p ∂volume.restrict A, model p ≤ 2048) →
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 →
    (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 →
    (∫ y, old y ∂σ₀) ≤ (Certificate.oldRim:ℝ) ∧
    (∫ y, new y ∂σ) ≤ (Certificate.newRim:ℝ) ∧
      |∫ y, fluxEntropy (old y) ∂σ₀| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
      |∫ y, fluxEntropy (new y) ∂σ| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) := by
  intro F F₀ q σ σ₀ hO hOld hNew hq hq2 he he2 hModel hErr hSquare
  have hF₀ : LipschitzWith 1 CapProfile.flat.height := by
    rw [show CapProfile.flat.height = fun _ ↦ 0 from funext CapProfile.flat_height]
    exact LipschitzWith.const' 0
  have hσ₀ : σ₀ univ ≤ ENNReal.ofReal (Certificate.rim : ℝ) := by
    change (μHE[2] : Measure Space).restrict (F₀ '' B) univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact r42_marked_surface_area_le CapProfile.flat hF₀ hBRim
  have hσ : σ univ ≤ ENNReal.ofReal (Certificate.rim : ℝ) := by
    change (μHE[2] : Measure Space).restrict (F '' A) univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact r42_marked_surface_area_le P h hARim
  let : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := ⟨hσ₀.trans_lt ENNReal.ofReal_lt_top⟩
  have hRim₀ : 0 ≤ (Certificate.rim : ℝ) := by norm_num [Certificate.rim,Certificate.w]
  have hArea₀ := measureReal_univ_le_of_le_ofReal hRim₀ hσ₀
  have hOInt : Integrable old σ₀ :=
    (integrable_const (128:ℝ)).mono' hO (hOld.mono fun y hy ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2)
  have hO₂B : ∀ᵐ y ∂σ₀, (old y)^2 ≤ (128:ℝ)^2 :=
    hOld.mono fun _ hy ↦ pow_le_pow_left₀ hy.1 hy.2 2
  have hO₂ : Integrable (fun y ↦ (old y)^2) σ₀ :=
    (integrable_const ((128:ℝ)^2)).mono' (hO.pow 2) (hO₂B.mono fun y hy ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (old y))] using hy)
  have hOMass := integral_mono_ae hOInt (integrable_const (128:ℝ)) (hOld.mono fun _ h ↦ h.2)
  rw [integral_const,smul_eq_mul] at hOMass
  have hOM : (∫ y, old y ∂σ₀) ≤ (Certificate.oldRim:ℝ) := by
    refine hOMass.trans ?_
    unfold Certificate.oldRim
    push_cast
    linarith only [hArea₀]
  have hOSq := integral_mono_ae hO₂ (integrable_const ((128:ℝ)^2)) hO₂B
  rw [integral_const,smul_eq_mul] at hOSq
  have hOS : (∫ y, (old y)^2 ∂σ₀) ≤ (2:ℝ)^48 := by
    refine hOSq.trans ?_
    norm_num [Certificate.rim,Certificate.w] at hArea₀ ⊢
    linarith only [hArea₀]
  obtain ⟨hNArea,hN,hN₂,hNMass,hNSq⟩ :=
    r42_new_rim_mass_and_moment P h hA hARim hq hq2 he he2 hModel hErr hSquare
  exact ⟨hOM,hNMass,certified_rim_entropies hOInt hN hO₂ hN₂
    (hOld.mono fun _ h ↦ h.1) hNew hArea₀ hNArea hOM hNMass hOS (hNSq.trans (by norm_num))⟩

end

end ABG4.Periodic
