module

public import ABG4.ActualSerialFineTileLaw
public import ABG4.RellichR42OrientedPeriod
public import ABG4.RellichR42OrientedSerialSite
public import ABG4.PhysicalActualDeepSiteCharge
public import ABG4.PhysicalActualFiniteAgeHigh
public import ABG4.PhysicalFineModelVariation

@[expose] public section
namespace ABG4.ActualSerialDeepAge
open Set Metric Filter Function MeasureTheory Harmonic Periodic Rellich TaperedGenerator
  ActualSerialSiteAffine ActualSerialSiteNormalization ActualSerialStageDensity
  ActualStageEntropyBalance ActualSerialFineTileLaw ActualSerialSiteGraphTrace
  MixedPhaseGeometry PhysicalStage PhysicalMixedLayout PhysicalMixedFiniteAge
  PhysicalEdgeStrip PhysicalEdgeFlux PhysicalMixedFineTiles PhysicalFineModelVariation
  PhysicalActualDeepSiteCharge PhysicalGroupFluxLaw WidthAgeFlux RoundedGenerator SixFaces
open scoped ENNReal ContDiff Topology

noncomputable section

private theorem markedCore_subset_plateau : r42MarkedCore ⊆ r42RimPlateau := by
  intro p hp
  have h : r42MarkedShift+p ∈ r42PeriodCoreSquare := r42MarkedCore_translation ▸ ⟨p,hp,rfl⟩
  have hBound : (Certificate.d:ℝ) ≤ 51/200 := by
    norm_num [Certificate.d,Certificate.a,Certificate.w]
  have hX := (abs_le.mpr h.1).trans hBound
  have hY := (abs_le.mpr h.2).trans hBound
  change |(-3/10:ℝ)+p.1| ≤ 51/200 at hX
  change |(-3/10:ℝ)+p.2| ≤ 51/200 at hY
  rw [show (-3:ℝ)/10+p.1 = p.1-3/10 by ring] at hX
  rw [show (-3:ℝ)/10+p.2 = p.2-3/10 by ring] at hY
  exact ⟨hX,hY⟩

private theorem graphJacobian_add_left (P : Phase → ℝ) (s p : Phase) :
    rellichGraphJacobian (fun q => P (s+q)) p = rellichGraphJacobian P (s+p) := by
  simp only [rellichGraphJacobian,rellichSlopeSq,fderiv_comp_add_left]

private theorem model_jacobian_comp_markedHorizontal {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) (s p : Phase) :
    rellichGraphJacobian (fun z => taperRoot d (rellichHorizontalPoint (s+z))) p =
      √(1+‖fderiv ℝ (taperRoot d) (r42MarkedHorizontal s p)‖^2) := by
  change rellichGraphJacobian (fun q => (taperRoot d ∘ rellichHorizontalPoint) (s+q)) p = _
  rw [graphJacobian_add_left,rellichGraphJacobian]
  rw [rellichSlopeSq_comp_horizontalPoint _ ((taperRoot_contDiff d hT).differentiable (by norm_num) _)]
  rfl

private theorem normal_comp_markedHorizontal {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ) (p : Phase) :
    let Q := serialPlacement (taperRoot d) n
    let s := r42MarkedShift
    unitSiteDensity B Q lam (n+1) (r42ProfileGraph (profile d) (r42MarkedHorizontal s p)) =
      r42SerialMarkedDensity d B n lam p := by
  intro Q s
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  have hF : r42ProfileGraph (profile d) (r42MarkedHorizontal s p) =
      r42TranslatedCartesianChart s (p,P p) := by
    rw [r42TranslatedCartesianChart_apply,← r42TracePoint_cartesian]
    change r42TracePoint (rellichHorizontalPoint (s+p)) ((profile d).height (rellichHorizontalPoint (s+p))) =
      r42TracePoint (rellichHorizontalPoint (s+p)) (P p)
    simp only [P,Function.comp_apply,r42TranslatedProfile_height,map_add]
  rw [hF]
  rfl

private theorem markedHorizontal_image_core :
    r42MarkedHorizontal r42MarkedShift '' r42MarkedCore = projectedCore := by
  let s := r42MarkedShift
  let H := r42MarkedHorizontal s
  have hs : Surjective H := by
    intro x
    let p : Phase := (x 0,x 1)
    refine ⟨p-s,?_⟩
    change rellichHorizontalPoint (s+(p-s)) = x
    rw [show s+(p-s) = p by abel]
    ext i
    fin_cases i <;> simp [p,rellichHorizontalPoint_apply]
  change H '' (H ⁻¹' projectedCore) = projectedCore
  exact Set.image_preimage_eq _ hs

private theorem ae_of_markedCore_horizontal {P : Ambient 2 → Prop}
    (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ p ∂volume.restrict r42MarkedCore, P (r42MarkedHorizontal r42MarkedShift p)) :
    ∀ᵐ x ∂volume.restrict projectedCore, P x := by
  have hEmb := measurableEmbedding_r42MarkedHorizontal r42MarkedShift
  have hMap := ((measurePreserving_r42MarkedHorizontal r42MarkedShift).restrict_image_emb hEmb r42MarkedCore).map_eq
  rw [markedHorizontal_image_core] at hMap
  rw [← hMap]
  exact (ae_map_iff hEmb.measurable.aemeasurable hP).2 h

private theorem integrable_of_markedCore_horizontal {f : Ambient 2 → ℝ} {g : Phase → ℝ}
    (hg : IntegrableOn g r42MarkedCore)
    (he : g =ᵐ[volume.restrict r42MarkedCore] fun p => f (r42MarkedHorizontal r42MarkedShift p)) :
    IntegrableOn f projectedCore := by
  have hEmb := measurableEmbedding_r42MarkedHorizontal r42MarkedShift
  have hMap := (measurePreserving_r42MarkedHorizontal r42MarkedShift).restrict_image_emb hEmb r42MarkedCore
  exact markedHorizontal_image_core ▸ ((hMap.integrable_comp_emb hEmb).1 (hg.congr he))

private theorem integral_eq_markedCore_horizontal {f : Ambient 2 → ℝ} {g : Phase → ℝ}
    (he : g =ᵐ[volume.restrict r42MarkedCore] fun p => f (r42MarkedHorizontal r42MarkedShift p)) :
    (∫ x in projectedCore, f x) = ∫ p in r42MarkedCore, g p := by
  rw [← r42_markedCore_horizontal_integral f]
  exact integral_congr_ae he.symm

set_option maxHeartbeats 1400000 in
/-- The true physical serial core densities give every fine-age analytic
input in the same old normalization as the eligible post aperture. -/
theorem actual_serial_coreFineFluxBounds {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun r : ℝ => planarFluxPotential (stage B 1 n)
        (Q.center+r • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : ContDiff ℝ 1 T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let u := r42ChartOldProfile Q (stage B 1 n) (octadicScale Q.exponent*lam)
    let U := r42ChartOddOld Q (stage B 1 n) lam
    let normal := unitSiteDensity B Q lam (n+1) ∘ r42ProfileGraph (profile d)
    let modelNormal := fun x => r42Alpha U x * √(Periodic.Q (scaledPhase x) (T (scaledPhase x)))
    let jac := r42ProfileJacobian (profile d)
    let modelJac := fun x => √(1+‖fderiv ℝ (taperRoot d) x‖^2)
    R42FlatOldSiteData u ∧ CoreFluxBounds normal modelNormal jac modelJac ∧
      (∫ x in projectedCore, modelJac x*modelNormal x) ≤
        (∫ x in projectedCore, r42Alpha U x)+(Certificate.P:ℝ) := by
  dsimp only
  let S := serialPlacement (taperRoot d) n
  let u := r42ChartOldProfile S (stage B 1 n) (octadicScale S.exponent*lam)
  let U := r42ChartOddOld S (stage B 1 n) lam
  let s := r42MarkedShift
  let N := unitSiteDensity B S lam (n+1) ∘ r42ProfileGraph (profile d)
  let M := fun x => r42Alpha U x * √(Periodic.Q (scaledPhase x) (T (scaledPhase x)))
  let J := r42ProfileJacobian (profile d)
  let J₀ := fun x => √(1+‖fderiv ℝ (taperRoot d) x‖^2)
  let f := r42MarkedHorizontal s
  let A := r42MarkedCore
  let μ := (volume : Measure Phase).restrict A
  let q := r42SerialMarkedDensity d B n lam
  let m := fun p => ‖r42ModelFluxVectorOf U d (s+p)‖
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  let j := rellichGraphJacobian P
  let j₀ := rellichGraphJacobian (fun p => taperRoot d (rellichHorizontalPoint (s+p)))
  have hRV (x : Ambient 2) : (1/8:ℝ) ≤ fieldVertical x (taperRoot d x) :=
    r42_taperRoot_vertical_one_eighth_from_boundary hT.continuous hTper d.height d.root hV x
  obtain ⟨hD,_,hUpper,hLower,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hData : R42FlatOldSiteData u := r42_chartOldProfile_data S hD hUpper hLower hCD hFlat hlam hRight
  have hqMeas : Measurable q := r42_oriented_core_density_measurable d B n lam
  have hRN := r42_oriented_core_rn d B n hlam
  obtain ⟨hPos,hDiff,hDiffSq,hSq,hqInt,_,_⟩ := r42_actual_oriented_serial_plateau_trace_budget
    d B n hlam hRight hT.continuous hRootSlope hRV hRise measurableSet_r42MarkedCore
    (markedCore_subset_plateau.trans (r42RimPlateau_subset_traceWindow d)) hqMeas.aestronglyMeasurable hRN
  obtain ⟨_,_,hMInt,_,hMass,_⟩ := r42_markedCore_weighted_period_budget_of_weights
    hData.phase_weights d hT hTper hV hMean
  have hq : ∀ p, N (f p) = q p := normal_comp_markedHorizontal d B n lam
  have hm : ∀ p ∈ A, M (f p) = m p := by
    intro p hp
    exact (r42_actual_oriented_core_model_formula d B n hlam hRight hp).symm
  have hJ : j =ᵐ[μ] fun p => J (f p) :=
    ae_mono Measure.restrict_le_self (ae_r42MarkedJacobian (profile d) s)
  have hJ₀ : ∀ p, j₀ p = J₀ (f p) := model_jacobian_comp_markedHorizontal d hT.continuous s
  have hJBounds := ae_r42_graphJacobian_error d hT.continuous hRootSlope hRV hRise ((s + ·) '' A)
  have hJacShift := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) A).quasiMeasurePreserving.ae hJBounds
  have hP : P = fun p => ((profile d).height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    simp only [P,Function.comp_apply,r42TranslatedProfile_height,map_add]
  have hJac : ∀ᵐ p ∂μ, (0 ≤ j p ∧ j p ≤ 2) ∧ |j p-j₀ p| ≤ (Certificate.J:ℝ) := by
    filter_upwards [hJacShift] with p hp
    change (0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2) ∧
      |rellichGraphJacobian P p-rellichGraphJacobian (fun p => taperRoot d (rellichHorizontalPoint (s+p))) p| ≤ _
    have hJt : j₀ p = rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint) (s+p) := by
      change rellichGraphJacobian (fun q => (taperRoot d ∘ rellichHorizontalPoint) (s+q)) p = _
      exact graphJacobian_add_left (taperRoot d ∘ rellichHorizontalPoint) s p
    change (0 ≤ j p ∧ j p ≤ 2) ∧ |j p-j₀ p| ≤ _
    rw [show j p = _ from congrArg (fun F => rellichGraphJacobian F p) hP,
      graphJacobian_add_left,hJt]
    exact hp
  have hActual : IntegrableOn (fun p => j p*q p) A := by
    refine (hqInt.const_mul 2).mono' ((measurable_rellichGraphJacobian P).aestronglyMeasurable.mul
      hqMeas.aestronglyMeasurable) ?_
    filter_upwards [hPos,hJac] with p hp hj
    rw [Real.norm_of_nonneg (mul_nonneg hj.1.1 hp.1)]
    exact mul_le_mul_of_nonneg_right hj.1.2 hp.1
  have hMMeas : Measurable M := by
    have hU : Measurable (r42Alpha U) :=
      ((ContinuousLinearMap.apply ℝ ℝ r42Normal).continuous.measurable.comp
        ((measurable_fderiv ℝ U).comp r42Plate.continuous.measurable))
    let g := fun x : Ambient 2 => (scaledPhase x,T (scaledPhase x))
    have hg : Continuous g := scaledPhase_contDiff.continuous.prodMk
      (hT.continuous.comp scaledPhase_contDiff.continuous)
    have hC₀ : Continuous (fun x : Ambient 2 => phaseU (g x).1 (g x).2) :=
      (partial_smooth (((1,0),0) : Phase × ℝ) (n := 1)).continuous.comp hg
    have hC₁ : Continuous (fun x : Ambient 2 => phaseV (g x).1 (g x).2) :=
      (partial_smooth (((0,1),0) : Phase × ℝ) (n := 1)).continuous.comp hg
    have hC₂ : Continuous (fun x : Ambient 2 => vertical (g x).1 (g x).2) :=
      (partial_smooth (((0,0),1) : Phase × ℝ) (n := 1)).continuous.comp hg
    have hQ : Continuous (fun x : Ambient 2 => Periodic.Q (g x).1 (g x).2) := by
      unfold Periodic.Q
      fun_prop
    exact hU.mul (Real.continuous_sqrt.comp hQ).measurable
  have hNMeas : Measurable N :=
    (((measurable_serialStageDensity B (n+1)).comp
      (S.chart.continuous.measurable.comp (measurableEmbedding_r42ProfileGraph _).measurable)).div_const lam)
  have hJMeas : Measurable J := measurable_r42ProfileJacobian (profile d)
  have hJ₀Meas : Measurable J₀ := Real.continuous_sqrt.measurable.comp
    (measurable_const.add ((measurable_fderiv ℝ (taperRoot d)).norm.pow_const 2))
  have hEqDiff : (fun p => q p-m p) =ᵐ[μ] fun p => N (f p)-M (f p) :=
    (ae_restrict_mem (μ := volume) measurableSet_r42MarkedCore).mono fun p hp =>
      congrArg₂ Sub.sub (hq p).symm (hm p hp).symm
  have hEqDiffSq : (fun p => (q p-m p)^2) =ᵐ[μ] fun p => (N (f p)-M (f p))^2 :=
    hEqDiff.mono fun p h => congrArg (fun z : ℝ => z^2) h
  have hEqM : (fun p => j₀ p*m p) =ᵐ[μ] fun p => J₀ (f p)*M (f p) :=
    (ae_restrict_mem (μ := volume) measurableSet_r42MarkedCore).mono fun p hp =>
      congrArg₂ Mul.mul (hJ₀ p) (hm p hp).symm
  have hEqN : (fun p => j p*q p) =ᵐ[μ] fun p => J (f p)*N (f p) :=
    hJ.mono fun p hp => congrArg₂ Mul.mul hp (hq p).symm
  refine ⟨hData,?_,?_⟩
  · refine ⟨integrable_of_markedCore_horizontal hActual hEqN,?_,
      integrable_of_markedCore_horizontal hMInt hEqM,?_,
      integrable_of_markedCore_horizontal hDiff hEqDiff,
      integrable_of_markedCore_horizontal hDiffSq hEqDiffSq,?_,?_,?_,?_⟩
    · apply ae_of_markedCore_horizontal (measurableSet_le measurable_const (hJMeas.mul hNMeas))
      filter_upwards [hEqN,hPos,hJac] with p he hp hj
      change 0 ≤ J (f p)*N (f p)
      rw [← he]
      exact mul_nonneg hj.1.1 hp.1
    · apply ae_of_markedCore_horizontal (measurableSet_le measurable_const (hJ₀Meas.mul hMMeas))
      filter_upwards [hEqM] with p he
      change 0 ≤ J₀ (f p)*M (f p)
      rw [← he]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · exact (integral_eq_markedCore_horizontal hEqDiffSq).le.trans hSq
    · apply ae_of_markedCore_horizontal ((measurableSet_le measurable_const hMMeas).inter
        (measurableSet_le hMMeas measurable_const))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_r42MarkedCore,hPos] with p hp h
      rw [hm p hp]
      exact ⟨norm_nonneg _,h.2⟩
    · apply ae_of_markedCore_horizontal ((measurableSet_le measurable_const hJMeas).inter
        (measurableSet_le hJMeas measurable_const))
      filter_upwards [hJ,hJac] with p hj h
      change 0 ≤ J (f p) ∧ J (f p) ≤ 2
      rw [← hj]
      exact h.1
    · apply ae_of_markedCore_horizontal
        (measurableSet_le (continuous_abs.measurable.comp (hJMeas.sub hJ₀Meas)) measurable_const)
      filter_upwards [hJ,hJac] with p hj h
      change |J (f p)-J₀ (f p)| ≤ (Certificate.J:ℝ)
      rw [← hj,← hJ₀ p]
      exact h.2
  · change |(∫ p in A, j₀ p*m p) - (∫ p in A,r42PhaseAlphaOf U (s+p))| ≤
      (Certificate.P:ℝ) at hMass
    have hAbs := (abs_le.mp hMass).2
    have hIE : (∫ x in projectedCore, J₀ x*M x) = ∫ p in A, j₀ p*m p :=
      integral_eq_markedCore_horizontal hEqM
    rw [← hIE] at hAbs
    have hAlpha : (∫ p in r42MarkedCore, r42PhaseAlphaOf U (s+p)) =
        ∫ x in projectedCore, r42Alpha U x := r42_markedCore_horizontal_integral _
    change (∫ p in A, r42PhaseAlphaOf U (s+p)) = (∫ x in projectedCore, r42Alpha U x) at hAlpha
    rw [hAlpha] at hAbs
    change (∫ x in projectedCore, J₀ x*M x) ≤ (∫ x in projectedCore, r42Alpha U x)+(Certificate.P:ℝ)
    linarith only [hAbs]

/-- In the homogeneous R42 construction, the sum of actual deep events
at each serial site is bounded by `actualAge` times its literal old core. -/
theorem actual_serial_deep_age_charge {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d))
    (hT : ContDiff ℝ 1 T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) (n : ℕ) :
    let Q := serialPlacement (taperRoot d) n
    (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B 1 n j)) ≤
      ENNReal.ofReal (Certificate.actualAge:ℝ)*oldPlaneLaw (stage B 1 n) Q projectedCore := by
  dsimp only
  obtain ⟨lam,hlam,hRight,_,_⟩ := r42_actual_serial_orientedSiteData B 1 n
  obtain ⟨hData,hFlux,hMass⟩ := actual_serial_coreFineFluxBounds d B n hlam hRight
    hT hTper hV hMean hRootSlope hRise
  exact actual_high_deep_age_le_serial_core B 1 n (highLabel_one _) hlam hFlux
    (actualFineTiles_model_ratio d hT.continuous hRootSlope hV hData) hData hMass
    (actual_serial_fineTile_eligible_post_law d B n hlam)


end

end ABG4.ActualSerialDeepAge
