module

public import ABG4.RellichR42RimCutoff
public import ABG4.RellichR42RimModel

@[expose] public section

namespace ABG4.Periodic

open Filter Harmonic MeasureTheory Metric PhysicalEntropyNear ReflectedKernel Rellich Set TaperedGenerator
open scoped ContDiff

noncomputable section

/-- The closed plateau of the widened cutoff in the shifted phase coordinates. -/
def r42RimPlateau : Set Phase :=
  {p | |p.1-3/10| ≤ 51/200 ∧ |p.2-3/10| ≤ 51/200}

theorem r42RimPlateau_subset_traceWindow {T : Phase → ℝ} (d : PeriodicGraphData T) :
    r42RimPlateau ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi :=
  fun _ hp ↦ r42RimCap_includes_plateau d hp.1 hp.2

private theorem r42MarkedPlate_norm_le {T : Phase → ℝ} (d : PeriodicGraphData T) {p : Phase}
    (hp : p ∈ rellichSquare (3/5)) :
    ‖r42Plate (rellichHorizontalPoint (r42MarkedShift+p))‖ ≤ 47/100 := by
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
    rellichHorizontalPoint
  have hN : P p ≤ 0 := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height_nonpos _
  have h := r42MarkedCap_radius d (w := (p,P p)) ⟨hp,le_rfl,hN.trans (by norm_num)⟩
  rw [r42TranslatedCartesianChart_apply, ← r42TracePoint_cartesian] at h
  exact (by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := rellichHorizontalPoint (r42MarkedShift+p)) (s := 0)
        (z := P p) (by simp)).trans (h.trans (by norm_num : (46:ℝ)/100 ≤ 47/100)))

set_option maxHeartbeats 1000000 in
/-- The actual post-site projected density on every measurable portion of
the wide plateau satisfies the exact trace error and a joint flux square moment. -/
theorem r42_actual_plateau_trace_budget
    {D E : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ y ∈ frontier D ∩ E,
      ‖y-o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (y-o) = 0)
    (hOldGeometry : ∀ y, ‖y-o‖ ≤ (74/100:ℝ)*t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y-o)))
    (hDepth : ∀ y ∈ E, ‖y-o‖ ≤ (39/100:ℝ)*t → -(2*epsilon*t) < plateHeight r42Normal (y-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {A : Set Phase} (hA : MeasurableSet A)
    (hAwin : A ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi)
    {q : Phase → ℝ} (hq : AEStronglyMeasurable q (volume.restrict A)) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart r42MarkedShift
    let model := fun p ↦ ‖r42ModelFluxVector D o t lam d (r42MarkedShift+p)‖
    (∀ᵐ p ∂volume.restrict A, q p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    (∀ᵐ p ∂volume.restrict A, 0 ≤ q p ∧ model p ≤ 2048) ∧
    IntegrableOn (fun p ↦ q p-model p) A ∧ IntegrableOn (fun p ↦ (q p-model p)^2) A ∧
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 ∧
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ (q p)^2) A ∧
    (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 := by
  intro P K U model hqId
  let μ := volume.restrict A
  let e := fun p ↦ cartGradSqWithin K
    (r42Residual D E o t lam ∘ r42TranslatedCartesianChart r42MarkedShift) (p,P p)
  have hAS : A ⊆ rellichSquare (3/5) := fun p hp ↦ (hAwin hp).2
  have hSfinite := (isCompact_Icc : IsCompact (rellichSquare (3/5))).measure_ne_top (μ := volume)
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (measure_ne_top_of_subset hAS hSfinite)⟩
  have hArea : μ.real univ ≤ 1 :=
    (by simpa only [μ,measureReal_restrict_apply_univ] using
      (measureReal_mono hAS hSfinite).trans r42MarkedCap_area)
  have hBottom (p : Phase) (hp : p ∈ A) :
      ‖r42TranslatedCartesianChart r42MarkedShift (p,P p)‖ ≤ 46/100 :=
    r42MarkedCap_radius d ⟨hAS hp,le_rfl,
      ((r42TranslatedProfile (profile d) _).height_nonpos _).trans (by norm_num)⟩
  obtain ⟨hi,_,_,hB⟩ := r42_actual_centered_site_rellich_trace hD hE hDE hConn hUpper hLower
    hContD hContE hGraft ht hlam hTraceGeometry hOldGeometry hDepth hRight d hT hRootSlope
    hRootVertical hRise hGraph r42MarkedShift (by norm_num) (by norm_num) r42RimPsi_contDiff
    (fun p _ ↦ r42RimPsi_top p) r42RimPsi_side_x r42RimPsi_side_y r42MarkedCap_area
    (fun _ hw ↦ r42MarkedCap_radius d hw) (fun w _ ↦ r42RimPsi_bounds w)
    (fun _ hw ↦ r42RimPsi_gradient hw.1.1)
  have he₀ (p : Phase) : 0 ≤ e p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEnergy : (∫ p, e p ∂μ) ≤ (Certificate.sqrtRellich : ℝ)^2 :=
    (setIntegral_mono_set hi (Eventually.of_forall he₀) (Eventually.of_forall hAwin)).trans hB
  have hLink₀ := ae_r42_centered_actual_flux_model_link hD hE hDE hConn hUpper hLower hContD hContE
    ht hlam hOldGeometry hRight d hT hRootSlope hRootVertical hRise hGraph r42MarkedShift
    (by norm_num : (0:ℝ) < 1/10) hA hAS hBottom
  have hLink : ∀ᵐ p ∂μ, |q p-model p| ≤ Real.sqrt (e p) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    filter_upwards [hqId,hLink₀] with p h₁ h₂
    rw [h₁]
    exact h₂
  have hModelMeas : AEStronglyMeasurable model μ :=
    ((r42_model_flux_norm_measurable D o t lam d hT).comp
      (continuous_const.add continuous_id : Continuous (r42MarkedShift + ·)).measurable).aestronglyMeasurable
  have hModelBounds : ∀ᵐ p ∂μ, 0 ≤ model p ∧ model p ≤ 2048 := by
    filter_upwards [ae_restrict_mem hA] with p hp
    exact ⟨norm_nonneg _, r42_model_flux_le_on_window hD hUpper (fun y hy ↦ hLower y (hDE hy))
      hContD ht hlam hOldGeometry hRight d _ (r42MarkedPlate_norm_le d (hAS hp))⟩
  obtain ⟨h₁,h₂,hQ⟩ := r42_flux_L2_of_rellich_budget hq hModelMeas (hi.mono_set hAwin)
    (Eventually.of_forall he₀) hArea hEnergy hLink
  have hm : Integrable model μ :=
    (integrable_const (μ := μ) (2048:ℝ)).mono' hModelMeas
      (hModelBounds.mono fun _ h ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  have hqi : Integrable q μ := by
    convert h₁.add hm using 1
    funext p
    simp
  have hC : Integrable (fun p ↦ 2*(q p-model p)^2 + 2*2048^2) μ :=
    (h₂.const_mul 2).add (integrable_const _)
  have hBound : ∀ᵐ p ∂μ, (q p)^2 ≤ 2*(q p-model p)^2+2*2048^2 := by
    filter_upwards [hModelBounds] with p hp
    have h := pow_le_pow_left₀ hp.1 hp.2 2
    nlinarith only [h,sq_nonneg (q p-2*model p)]
  have hq₂ : Integrable (fun p ↦ (q p)^2) μ :=
    hC.mono' (hq.pow 2) (hBound.mono fun p hp ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (q p))] using hp)
  have hqModel : ∀ᵐ p ∂μ, 0 ≤ q p ∧ model p ≤ 2048 := by
    filter_upwards [hqId,hModelBounds] with p hp hm
    rw [hp]
    exact ⟨norm_nonneg _,hm.2⟩
  refine ⟨hqModel,
    h₁,h₂,hQ,hqi,hq₂,(integral_mono_ae hq₂ hC hBound).trans ?_⟩
  rw [integral_add (h₂.const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
  have hQOne : (Certificate.Q:ℝ)^2 ≤ 1 := by
    norm_num [Certificate.Q,Certificate.sqrtRellich,Certificate.eps,Certificate.delta]
  linarith only [hArea,hQ.trans hQOne]

end

end ABG4.Periodic
