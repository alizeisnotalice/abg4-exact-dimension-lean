module

public import ABG4.RellichR42PeriodicCore
public import ABG4.RellichR42OrientedCore
public import ABG4.ActualSerialSiteGraphTrace

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteAffine ABG4.ActualSerialSiteGraphTrace
open ABG4.ActualSerialSiteNormalization ABG4.ActualSerialStageDensity
open ABG4.MixedPhaseGeometry ABG4.PhysicalEntropyNear ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator
open ABG4.SixFaces ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-- The reflected old profile in the marked frame supplies exactly the old
phase and logarithmic weights required for periodic averaging. -/
theorem R42FlatOldSiteData.phase_weights {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    R42PhaseWeights (r42FlatOdd u) := by
  let U := r42FlatOdd u
  refine r42_phase_weights_of_reflected_old ?_ ?_
  · intro p hp
    let x := rellichHorizontalPoint p
    have hx : ‖r42Plate x‖ ≤ 355/1000 := r42_period_core_plate_radius hp
    have hx' : ‖r42Plate x‖ ≤ 47/100 := hx.trans (by norm_num)
    have hN : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
    have hZ : plateHeight r42Normal (r42Plate x) = 0 := by
      rw [r42_normal_height]
      rfl
    have hB := (oddHalfBallData_normal_bounds_at_47_100_and_355_1000 hN data.continuous
      data.nonneg data.zero data.smooth data.laplacian data.normalized).2 (r42Plate x) hx hZ
    have hD : DifferentiableAt ℝ U (r42Plate x + (0:ℝ) • r42Normal) := by
      rw [zero_smul, add_zero]
      exact (data.trace_regular.2 _ hx').1.differentiableAt (by norm_num)
    have hPath : HasDerivAt (fun s : ℝ ↦ r42Plate x + s • r42Normal) r42Normal 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add (r42Plate x)
    have hd := hD.hasFDerivAt.comp_hasDerivAt 0 hPath
    have hEq : deriv (U ∘ fun s : ℝ ↦ r42Plate x + s • r42Normal) 0 = r42Alpha U x := by
      simpa only [zero_smul, add_zero, r42Alpha] using hd.deriv
    change r42Alpha U x ∈ Icc (1/16) 128
    have hLo : (1/16:ℝ) ≤ r42Alpha U x := by
      rw [← hEq]
      exact hB
    exact ⟨hLo, (le_abs_self _).trans (data.alpha_abs_le hx')⟩
  · intro p hp
    have h := data.trace_regular.2 _ ((r42_period_core_plate_radius hp).trans (by norm_num))
    exact ⟨h.1,h.2.1⟩

theorem r42_oriented_core_rn {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let Q := serialPlacement (taperRoot d) n
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := r42ChartPotential Q (stage B 1 (n+1)) (octadicScale Q.exponent*lam) ∘
      r42TranslatedCartesianChart r42MarkedShift
    ∀ᵐ p ∂volume.restrict r42MarkedCore, r42SerialMarkedDensity d B n lam p =
      ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ := by
  let Q := serialPlacement (taperRoot d) n
  let s := r42MarkedShift
  let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal s
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘
    rellichHorizontalPoint
  have hAS : r42MarkedCore ⊆ rellichSquare (3/5) :=
    fun p hp ↦ (r42MarkedCore_subset_traceWindow d hp).2
  have hG := ae_actual_serial_marked_graph_density d B n hlam measurableSet_r42MarkedCore hAS
  have he (p : Phase) : r42TranslatedCartesianChart s (p,P p) = F p := by
    change r42TranslatedCartesianChart s
      (p,(r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height
        (rellichHorizontalPoint p)) = r42ProfileGraph (profile d) (r42MarkedHorizontal s p)
    rw [r42TranslatedCartesianChart_apply, ← r42TracePoint_cartesian,
      r42TranslatedProfile_height, ← map_add]
    rfl
  filter_upwards [hG] with p hp
  change unitSiteDensity B Q lam (n+1) (r42TranslatedCartesianChart s (p,P p)) = _
  rw [he]
  exact hp

theorem r42_oriented_core_density_measurable {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ) :
    Measurable (r42SerialMarkedDensity d B n lam) := by
  let Q := serialPlacement (taperRoot d) n
  let s := r42MarkedShift
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  have hC : Continuous (r42TranslatedCartesianChart s : Phase × ℝ → Space) := by
    rw [show (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint from
      funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hP : Continuous P := (r42TranslatedProfile (profile d) _).continuous_height.comp
    rellichHorizontalPoint.continuous
  exact ((measurable_serialStageDensity B (n+1)).comp
    (Q.chart.continuous.comp (hC.comp (continuous_id.prodMk hP))).measurable).div_const lam

private theorem r42_fluxEntropy_abs_le_sq_add_one {x : ℝ} (hx : 0 ≤ x) :
    |fluxEntropy x| ≤ x^2 + 1 := by
  rcases hx.eq_or_lt with rfl | hxPos
  · norm_num [fluxEntropy]
  by_cases h : x ≤ 1
  · refine (show |fluxEntropy x| ≤ 1 from ?_).trans (by nlinarith only [sq_nonneg x])
    unfold fluxEntropy
    rw [mul_comm]
    exact (Real.abs_log_mul_self_lt _ hxPos h).le
  · have hx₁ := (lt_of_not_ge h).le
    have hLog : 0 ≤ Real.log x := Real.log_nonneg hx₁
    rw [fluxEntropy, abs_of_nonneg (mul_nonneg hxPos.le hLog),pow_two]
    have hLog' := (Real.log_le_sub_one_of_pos hxPos).trans (sub_le_self _ zero_le_one)
    exact (mul_le_mul_of_nonneg_left hLog' hxPos.le).trans (le_add_of_nonneg_right zero_le_one)

private theorem r42_serial_weighted_rn_integrable {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ)
    (hJ : ∀ᵐ p ∂volume.restrict r42MarkedCore,
      let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint
      0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2)
    (hq : IntegrableOn (r42SerialMarkedDensity d B n lam) r42MarkedCore)
    (hqSq : IntegrableOn (fun p ↦ (r42SerialMarkedDensity d B n lam p)^2) r42MarkedCore)
    (hq₀ : 0 ≤ᵐ[volume.restrict r42MarkedCore] r42SerialMarkedDensity d B n lam) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let J := rellichGraphJacobian P
    let q := r42SerialMarkedDensity d B n lam
    IntegrableOn (fun p ↦ J p*q p) r42MarkedCore ∧
      IntegrableOn (fun p ↦ J p*fluxEntropy (q p)) r42MarkedCore := by
  let μ := volume.restrict r42MarkedCore
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
    rellichHorizontalPoint
  let J := rellichGraphJacobian P
  let q := r42SerialMarkedDensity d B n lam
  have hSub : r42MarkedCore ⊆ rellichSquare (3/5) :=
    fun p hp ↦ (r42MarkedCore_subset_traceWindow d hp).2
  have hFin : volume r42MarkedCore ≠ ⊤ :=
    measure_ne_top_of_subset hSub ((isCompact_Icc : IsCompact (rellichSquare (3/5))).measure_ne_top)
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict r42MarkedCore) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hFin⟩
  have hqM : Measurable q := r42_oriented_core_density_measurable d B n lam
  have hJM : Measurable J := measurable_rellichGraphJacobian P
  have hJ' : ∀ᵐ p ∂μ, 0 ≤ J p ∧ J p ≤ 2 := hJ
  constructor
  · apply (hq.const_mul 2).mono' (hJM.mul hqM).aestronglyMeasurable
    filter_upwards [hJ',hq₀] with p hpJ hpq
    have hpq' : 0 ≤ q p := hpq
    change ‖J p*q p‖ ≤ 2*q p
    rw [Real.norm_of_nonneg (mul_nonneg hpJ.1 hpq')]
    exact mul_le_mul_of_nonneg_right hpJ.2 hpq'
  · have hqL := hqM.mul (Real.measurable_log.comp hqM)
    apply ((hqSq.add (integrable_const (μ := μ) (1:ℝ))).const_mul 2).mono'
      (hJM.mul hqL).aestronglyMeasurable
    filter_upwards [hJ',hq₀] with p hpJ hpq
    have hpq' : 0 ≤ q p := hpq
    change ‖J p*fluxEntropy (q p)‖ ≤ 2*((q p)^2+1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpJ.1]
    exact mul_le_mul hpJ.2 (r42_fluxEntropy_abs_le_sq_add_one hpq') (abs_nonneg _)
      (by norm_num)

/-- The marked Cartesian phase variables carry the exact old plate
integrals to the physical projected square. -/
theorem r42_markedCore_horizontal_integral (f : Ambient 2 → ℝ) :
    (∫ p in r42MarkedCore, f (r42MarkedHorizontal r42MarkedShift p)) =
      ∫ x in ABG4.PhysicalEdgeStrip.projectedCore, f x := by
  let s := r42MarkedShift
  let H := r42MarkedHorizontal s
  have hs : Surjective H := by
    intro x
    let p : Phase := (x 0,x 1)
    refine ⟨p-s,?_⟩
    change rellichHorizontalPoint (s+(p-s)) = x
    rw [show s+(p-s) = p by abel]
    ext i
    fin_cases i <;> simp [p, rellichHorizontalPoint_apply]
  have hImage : H '' r42MarkedCore = ABG4.PhysicalEdgeStrip.projectedCore := by
    change H '' (H ⁻¹' ABG4.PhysicalEdgeStrip.projectedCore) = _
    exact Set.image_preimage_eq _ hs
  rw [← hImage]
  exact ((measurePreserving_r42MarkedHorizontal s).setIntegral_image_emb
    (measurableEmbedding_r42MarkedHorizontal s) f r42MarkedCore).symm

/-- The actual serial core comparison after weighted averaging with the true
periodic phase means. The RN identity comes from the regular rotated
affine graph charts of the installed stage. -/
theorem r42_actual_oriented_marked_core_after_period {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + r • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : ContDiff ℝ 1 T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let U := r42ChartOddOld Q (stage B 1 n) lam
    let a := fun p ↦ r42PhaseAlphaOf U (r42MarkedShift+p)
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let J := rellichGraphJacobian P
    let q := r42SerialMarkedDensity d B n lam
    let S := r42MarkedCore
    |(∫ p in S, J p*q p)-(∫ p in S,a p)| ≤ (Certificate.coreMass:ℝ) ∧
      (∫ p in S, J p*fluxEntropy (q p))-(∫ p in S,fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in S,a p)+(Certificate.coreEntropy:ℝ) ∧
      IntegrableOn a S ∧ IntegrableOn (fluxEntropy ∘ a) S ∧
      IntegrableOn (fun p ↦ J p*q p) S ∧ IntegrableOn (fun p ↦ J p*fluxEntropy (q p)) S := by
  let Q := serialPlacement (taperRoot d) n
  let U := r42ChartOddOld Q (stage B 1 n) lam
  let s := r42MarkedShift
  let A := r42MarkedCore
  let μ := volume.restrict A
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  let J := rellichGraphJacobian P
  let q := r42SerialMarkedDensity d B n lam
  have hRootV (x : Ambient 2) : (1/8:ℝ) ≤ fieldVertical x (taperRoot d x) :=
    r42_taperRoot_vertical_one_eighth_from_boundary hT.continuous hTper d.height d.root hV x
  have hRN := r42_oriented_core_rn d B n hlam
  obtain ⟨hMass,hEntropy⟩ := r42_actual_oriented_serial_core_entropy
    d B n hlam hRight hT.continuous hRootSlope hRootV hRise hRN
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hData := r42_chartOldProfile_data Q hD hDU hDL hCD hFlat hlam hRight
  have hWeights : R42PhaseWeights U := hData.phase_weights
  obtain ⟨hA,hAE,hModelM,hModelE,hPM,hPE⟩ :=
    r42_markedCore_weighted_period_budget_of_weights hWeights d hT hTper hV hMean
  have hqM : AEStronglyMeasurable q μ := (r42_oriented_core_density_measurable d B n lam).aestronglyMeasurable
  have hPlateau : A ⊆ r42RimPlateau := by
    intro p hp
    have h : s+p ∈ r42PeriodCoreSquare := r42MarkedCore_translation ▸ ⟨p,hp,rfl⟩
    have hBound : (Certificate.d:ℝ) ≤ 51/200 := by
      norm_num [Certificate.d,Certificate.a,Certificate.w]
    have hX := (abs_le.mpr h.1).trans hBound
    have hY := (abs_le.mpr h.2).trans hBound
    change |(-3/10:ℝ)+p.1| ≤ 51/200 at hX
    change |(-3/10:ℝ)+p.2| ≤ 51/200 at hY
    rw [show (-3:ℝ)/10+p.1 = p.1-3/10 by ring] at hX
    rw [show (-3:ℝ)/10+p.2 = p.2-3/10 by ring] at hY
    exact ⟨hX,hY⟩
  obtain ⟨hPos,_,_,_,hq,hqSq,_⟩ := r42_actual_oriented_serial_plateau_trace_budget
    d B n hlam hRight hT.continuous hRootSlope hRootV hRise measurableSet_r42MarkedCore
    (hPlateau.trans (r42RimPlateau_subset_traceWindow d)) hqM hRN
  have hJac₀ := ae_r42_graphJacobian_error d hT.continuous hRootSlope hRootV hRise ((s + ·) '' A)
  have hJacShift := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) A).quasiMeasurePreserving.ae hJac₀
  have hP : P = fun p ↦ ((profile d).height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    dsimp only [P, Function.comp_apply]
    rw [r42TranslatedProfile_height,map_add]
  have hJac : ∀ᵐ p ∂μ, 0 ≤ J p ∧ J p ≤ 2 := by
    filter_upwards [hJacShift] with p hp
    change 0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2
    rw [hP]
    simpa only [rellichGraphJacobian,rellichSlopeSq,fderiv_comp_add_left] using hp.1
  obtain ⟨hNewM,hNewE⟩ := r42_serial_weighted_rn_integrable d B n lam hJac hq hqSq (hPos.mono fun _ hp ↦ hp.1)
  rw [integral_sub hNewM hModelM] at hMass
  rw [integral_sub hNewE hModelE] at hEntropy
  obtain ⟨hMass',hEntropy'⟩ := core_after_period_average hMass hEntropy hPM hPE
  exact ⟨hMass',hEntropy',hA,hAE,hNewM,hNewE⟩

#print axioms R42FlatOldSiteData.phase_weights
#print axioms r42_markedCore_horizontal_integral
#print axioms r42_actual_oriented_marked_core_after_period

end

end ABG4.Periodic
