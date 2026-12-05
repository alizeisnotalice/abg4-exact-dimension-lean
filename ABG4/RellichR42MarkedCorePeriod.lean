module

public import ABG4.RellichR42OldCoreMass

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.ReflectedKernel ABG4.Rellich
open ABG4.RoundedGenerator ABG4.TaperedGenerator
open Filter Function Harmonic MeasureTheory Metric Set
open scoped ContDiff ENNReal

noncomputable section

private theorem r42_projected_core_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {new model J J₀ : X → ℝ}
    (hNew : AEStronglyMeasurable new μ) (hModel : AEStronglyMeasurable model μ)
    (hJ : AEStronglyMeasurable J μ) (hJ₀ : AEStronglyMeasurable J₀ μ)
    (hDiff : Integrable (fun x ↦ new x-model x) μ)
    (hDiffSq : Integrable (fun x ↦ (new x-model x)^2) μ)
    (hNewPos : 0 ≤ᵐ[μ] new)
    (hModelBound : ∀ᵐ x ∂μ, (1/128:ℝ) ≤ model x ∧ model x ≤ 2048)
    (hJBound : ∀ᵐ x ∂μ, 0 ≤ J x ∧ J x ≤ 2)
    (hJ₀Pos : 0 ≤ᵐ[μ] J₀)
    {η : ℝ} (hJac : ∀ᵐ x ∂μ, |J x-J₀ x| ≤ η) :
    Integrable (fun x ↦ J x*new x) μ ∧
      Integrable (fun x ↦ J x*fluxEntropy (new x)) μ ∧
      Integrable (fun x ↦ J₀ x*model x) μ ∧
      Integrable (fun x ↦ J₀ x*fluxEntropy (model x)) μ := by
  have hNewLog := (Real.measurable_log.comp_aemeasurable hNew.aemeasurable).aestronglyMeasurable
  have hModelLog := (Real.measurable_log.comp_aemeasurable hModel.aemeasurable).aestronglyMeasurable
  have hModelEnt : AEStronglyMeasurable (fun x ↦ fluxEntropy (model x)) μ :=
    hModel.mul hModelLog
  have hNewEnt : AEStronglyMeasurable (fun x ↦ fluxEntropy (new x)) μ :=
    hNew.mul hNewLog
  have hJac₀ : ∀ᵐ x ∂μ, 0 ≤ J₀ x ∧ J₀ x ≤ 2+η := by
    filter_upwards [hJBound,hJ₀Pos,hJac] with x hj hj₀ hη
    exact ⟨hj₀,by linarith only [hj.2,(abs_le.mp hη).1]⟩
  have hM : Integrable (fun x ↦ J₀ x*model x) μ := by
    apply (integrable_const (μ := μ) ((2+η)*2048)).mono' (hJ₀.mul hModel)
    filter_upwards [hJac₀,hModelBound] with x hj hm
    have hₘ : 0 ≤ model x := (by norm_num : (0:ℝ) ≤ 1/128).trans hm.1
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hj.1 hₘ)]
    exact mul_le_mul hj.2 hm.2 hₘ (hj.1.trans hj.2)
  have hE : Integrable (fun x ↦ J₀ x*fluxEntropy (model x)) μ := by
    apply (integrable_const (μ := μ) ((2+η)*(1+(2048:ℝ)^2))).mono' (hJ₀.mul hModelEnt)
    filter_upwards [hJac₀,hModelBound] with x hj hm
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hj.1]
    apply mul_le_mul hj.2 _ (abs_nonneg _) (hj.1.trans hj.2)
    have hₘ : 0 < model x := (by norm_num : (0:ℝ) < 1/128).trans_le hm.1
    by_cases h₁ : model x ≤ 1
    · unfold fluxEntropy
      rw [mul_comm]
      exact (Real.abs_log_mul_self_lt _ hₘ h₁).le.trans (by norm_num)
    · have h₁' : 1 ≤ model x := (lt_of_not_ge h₁).le
      have hLog := Real.log_nonneg h₁'
      rw [fluxEntropy,abs_of_nonneg (mul_nonneg hₘ.le hLog)]
      have hLogBound := (Real.log_le_sub_one_of_pos hₘ).trans (by linarith : model x-1 ≤ 2048)
      exact (mul_le_mul hm.2 hLogBound hLog (by norm_num)).trans (by norm_num)
  have hDM : Integrable (fun x ↦ J x*new x-J₀ x*model x) μ := by
    apply ((hDiff.abs.const_mul 2).add (integrable_const (μ := μ) (2048*η))).mono'
      ((hJ.mul hNew).sub (hJ₀.mul hModel))
    filter_upwards [hModelBound,hJBound,hJac] with x hm hj hη
    rw [Real.norm_eq_abs]
    exact core_mass_pointwise ((by norm_num : (0:ℝ) ≤ 1/128).trans hm.1) hm.2 hj.1 hj.2 hη
  have hDE : Integrable (fun x ↦ J x*fluxEntropy (new x)-J₀ x*fluxEntropy (model x)) μ := by
    apply ((((hDiff.abs.const_mul 10).add (hDiffSq.const_mul 128)).const_mul 2).add
      (integrable_const (μ := μ) ((2:ℝ)^15*η))).mono'
      ((hJ.mul hNewEnt).sub (hJ₀.mul hModelEnt))
    filter_upwards [hNewPos,hModelBound,hJBound,hJac] with x hn hm hj hη
    rw [Real.norm_eq_abs]
    exact core_entropy_pointwise hn hm.1 hm.2 hj.1 hj.2 hη
  exact ⟨(hDM.add hM).congr (ae_of_all μ fun x ↦ sub_add_cancel _ _),
    (hDE.add hE).congr (ae_of_all μ fun x ↦ sub_add_cancel _ _),hM,hE⟩

set_option maxHeartbeats 1500000 in
/-- The physical marked core estimates after actual weighted periodic
averaging. The actual and model projected densities are integrable by the
marked Rellich trace. The old mass strictly exceeds the certificate floor. -/
theorem r42_actual_marked_core_after_period
    {D E : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ y ∈ frontier D ∩ E,
      ‖y - o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (y-o) = 0)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hDepth : ∀ y ∈ E, ‖y - o‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < plateHeight r42Normal (y-o))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {new : Phase → ℝ} (hNew : AEStronglyMeasurable new (volume.restrict r42MarkedCore)) :
    let s := r42MarkedShift
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart s
    (∀ᵐ p ∂volume.restrict r42MarkedCore,
      new p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    let a := fun p ↦ r42OldPhaseAlpha D o t lam (s+p)
    let J := rellichGraphJacobian P
    |(∫ p in r42MarkedCore, J p*new p)-(∫ p in r42MarkedCore,a p)| ≤ (Certificate.coreMass:ℝ) ∧
      (∫ p in r42MarkedCore, J p*fluxEntropy (new p))-(∫ p in r42MarkedCore,fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in r42MarkedCore,a p)+(Certificate.coreEntropy:ℝ) ∧
      (Certificate.aMin:ℝ) < (∫ p in r42MarkedCore,a p) ∧
      IntegrableOn (fun p ↦ J p*new p) r42MarkedCore ∧
      IntegrableOn (fun p ↦ J p*fluxEntropy (new p)) r42MarkedCore := by
  intro s P K U hNewId a J
  let A := r42MarkedCore
  let μ := volume.restrict A
  let r := fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))
  let model := fun p ↦ ‖r42ModelFluxVector D o t lam d (s+p)‖
  let J₀ := rellichGraphJacobian r
  let e := fun p ↦ cartGradSqWithin K (r42Residual D E o t lam ∘ r42TranslatedCartesianChart s) (p,P p)
  have hRootVertical (x : Ambient 2) : (1/8:ℝ) ≤ fieldVertical x (taperRoot d x) :=
    r42_taperRoot_vertical_one_eighth_from_boundary hT.continuous hTper d.height d.root hV x
  have hWin : A ⊆ rellichTraceWindow P (3/5) r42MarkedPsi := r42MarkedCore_subset_traceWindow d
  have hAS : A ⊆ rellichSquare (3/5) := fun p hp ↦ (hWin hp).2
  have hAFinite : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hAS ((isCompact_Icc : IsCompact (rellichSquare (3/5))).measure_ne_top)
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hAFinite⟩
  have hArea : μ.real univ ≤ 1 := by
    rw [show μ.real univ = volume.real A from measureReal_restrict_apply_univ _]
    exact (measureReal_mono (μ := volume) hAS
      ((isCompact_Icc : IsCompact (rellichSquare (3/5))).measure_ne_top)).trans r42MarkedCap_area
  have hBottom (p : Phase) (hp : p ∈ A) : ‖r42TranslatedCartesianChart s (p,P p)‖ ≤ 46/100 :=
    r42MarkedCap_radius d ⟨hAS hp,le_rfl,((r42TranslatedProfile (profile d) _).height_nonpos _).trans
      (by norm_num)⟩
  have hModelBound : ∀ᵐ p ∂μ, 1/128 ≤ model p ∧ model p ≤ 2048 := by
    filter_upwards [ae_restrict_mem measurableSet_r42MarkedCore] with p hp
    have hp' : s+p ∈ r42PeriodCoreSquare := by
      rw [← r42MarkedCore_translation]
      exact ⟨p,hp,rfl⟩
    have hd : (Certificate.d:ℝ) < core := by norm_num [core,Certificate.d,Certificate.a,Certificate.w]
    exact r42_smooth_core_model_norm_bounds hD hUpper (fun y hy ↦ hLower y (hDE hy))
      hContD ht hlam hOldGeometry hRight d hRootVertical
      ((abs_le.mpr hp'.1).trans_lt hd) ((abs_le.mpr hp'.2).trans_lt hd)
  have hModelMeas : AEStronglyMeasurable model μ :=
    ((r42_model_flux_norm_measurable D o t lam d hT.continuous).comp
      (continuous_const.add continuous_id : Continuous (s + ·)).measurable).aestronglyMeasurable
  have hJac' := ae_r42_graphJacobian_error d hT.continuous hRootSlope hRootVertical hRise ((s + ·) '' A)
  have hJacShift := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) A).quasiMeasurePreserving.ae hJac'
  have hPJ : P = fun p ↦ ((profile d).height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    dsimp only [P, Function.comp_apply]
    rw [r42TranslatedProfile_height,map_add]
  have hJac : ∀ᵐ p ∂μ, (0 ≤ J p ∧ J p ≤ 2) ∧ |J p-J₀ p| ≤ (Certificate.J:ℝ) := by
    filter_upwards [hJacShift] with p hp
    change (0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2) ∧
      |rellichGraphJacobian P p-rellichGraphJacobian r p| ≤ _
    rw [hPJ, show r = fun p ↦ (taperRoot d ∘ rellichHorizontalPoint) (s+p) from rfl]
    simpa only [rellichGraphJacobian,rellichSlopeSq,fderiv_comp_add_left] using hp
  obtain ⟨hi,_,_,hEnergy⟩ := r42_actual_centered_site_rellich_trace hD hE hDE hConn hUpper hLower
    hContD hContE hGraft ht hlam hTraceGeometry hOldGeometry hDepth hRight d hT.continuous
    hRootSlope hRootVertical hRise hGraph s (by norm_num : (0:ℝ) ≤ 3/5)
    (by norm_num : (0:ℝ) < 1/10) r42MarkedPsi_contDiff (fun p _ ↦ r42MarkedPsi_top p)
    r42MarkedPsi_side_x r42MarkedPsi_side_y r42MarkedCap_area
    (fun _ ↦ r42MarkedCap_radius d) (fun w _ ↦ r42MarkedPsi_bounds w)
    (fun _ hw ↦ r42MarkedPsi_gradient hw.1.1)
  have hEnergyA : (∫ p, e p ∂μ) ≤ (Certificate.sqrtRellich:ℝ)^2 :=
    (setIntegral_mono_set hi (ae_of_all _ fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
      (ae_of_all _ hWin)).trans hEnergy
  have hLink₀ := ae_r42_centered_actual_flux_model_link hD hE hDE hConn hUpper hLower hContD
    hContE ht hlam hOldGeometry hRight d hT.continuous hRootSlope hRootVertical hRise hGraph s
    (by norm_num : (0:ℝ) < 1/10) measurableSet_r42MarkedCore hAS hBottom
  have hLink : ∀ᵐ p ∂μ, |new p-model p| ≤ Real.sqrt (e p) +
      ((2 : ℝ)^33 * (Certificate.eps:ℝ) + (2:ℝ)^29 * (Certificate.delta:ℝ)^2) := by
    filter_upwards [hNewId,hLink₀] with p hp h
    rw [hp]
    exact h
  have hNew₀ : 0 ≤ᵐ[μ] new := hNewId.mono fun p hp ↦ hp ▸ norm_nonneg _
  obtain ⟨hDiff,hDiffSq,hTrace⟩ := r42_flux_L2_of_rellich_budget hNew hModelMeas (hi.mono_set hWin)
    (ae_of_all μ fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hArea hEnergyA hLink
  have hJm := (measurable_rellichGraphJacobian P).aestronglyMeasurable (μ := μ)
  have hJ₀m := (measurable_rellichGraphJacobian r).aestronglyMeasurable (μ := μ)
  have hJa := hJac.mono fun _ hp ↦ hp.1
  have hJError := hJac.mono fun _ hp ↦ hp.2
  obtain ⟨hNewM,hNewE,hModelM,hModelE⟩ := r42_projected_core_integrable
    hNew hModelMeas hJm hJ₀m hDiff hDiffSq hNew₀ hModelBound hJa
    (ae_of_all μ fun _ ↦ Real.sqrt_nonneg _) hJError
  obtain ⟨hMass,hEntropy⟩ := core_trace_bounds
    hNew hModelMeas hJm hJ₀m hDiff hDiffSq hNew₀ hModelBound hJa
    (by exact_mod_cast (show 0 < Certificate.Q by decide +kernel))
    (by exact_mod_cast (show 0 ≤ Certificate.J by decide +kernel)) hJError hArea hTrace
  obtain ⟨hPeriodMass,hPeriodEntropy⟩ := r42_markedCore_weighted_period_budget hD hUpper
    (fun y hy ↦ hLower y (hDE hy)) hContD ht hlam hOldGeometry hRight d hT hTper hV hMean
  rw [integral_sub hNewM hModelM] at hMass
  rw [integral_sub hNewE hModelE] at hEntropy
  obtain ⟨hCoreMass,hCoreEntropy⟩ := core_after_period_average hMass hEntropy hPeriodMass hPeriodEntropy
  exact ⟨hCoreMass,hCoreEntropy,r42_marked_old_core_mass_strict hD hUpper
    (fun y hy ↦ hLower y (hDE hy)) hContD ht hlam hOldGeometry hRight,hNewM,hNewE⟩

#print axioms r42_actual_marked_core_after_period

end
end ABG4.Periodic
