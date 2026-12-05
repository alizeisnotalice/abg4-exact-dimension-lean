module

public import ABG4.RellichR42OrientedPlateau

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteNormalization ABG4.ActualSerialStageDensity
open ABG4.MixedPhaseGeometry ABG4.PhysicalEntropyNear ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator
open ABG4.SixFaces ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

noncomputable section

private theorem flat_alpha_lower {u : Space → ℝ} (data : R42FlatOldSiteData u)
    {x : Ambient 2} (hx : ‖r42Plate x‖ ≤ 355/1000) :
    (1/16:ℝ) ≤ r42Alpha (r42FlatOdd u) x := by
  let U := r42FlatOdd u
  have hN : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  have hZ : plateHeight r42Normal (r42Plate x) = 0 := by
    rw [r42_normal_height]
    rfl
  have hb := (oddHalfBallData_normal_bounds_at_47_100_and_355_1000 hN data.continuous
    data.nonneg data.zero data.smooth data.laplacian data.normalized).2 (r42Plate x) hx hZ
  have hD : DifferentiableAt ℝ U (r42Plate x + (0:ℝ) • r42Normal) := by
    rw [zero_smul, add_zero]
    exact (data.trace_regular.2 _ (hx.trans (by norm_num))).1.differentiableAt (by norm_num)
  have hw : HasDerivAt (fun s : ℝ ↦ r42Plate x + s • r42Normal) r42Normal 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add (r42Plate x)
  have hd := hD.hasFDerivAt.comp_hasDerivAt 0 hw
  have hEq : deriv (fun s : ℝ ↦ U (r42Plate x + s • r42Normal)) 0 = r42Alpha U x := by
    change deriv (U ∘ fun s : ℝ ↦ r42Plate x + s • r42Normal) 0 = r42Alpha U x
    simpa only [zero_smul, add_zero, r42Alpha] using hd.deriv
  rw [← hEq]
  exact hb

private theorem flat_model_lower {u : Space → ℝ} (data : R42FlatOldSiteData u)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hRootV : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x)) {p : Phase}
    (hp : ‖r42Plate (rellichHorizontalPoint p)‖ ≤ 355/1000) :
    (1/128:ℝ) ≤ ‖r42ModelFluxVectorOf (r42FlatOdd u) d p‖ := by
  let x := rellichHorizontalPoint p
  let a := r42Alpha (r42FlatOdd u) x
  let r := taperRoot d x
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let m := r42ModelFluxVectorOf (r42FlatOdd u) d p
  have hDF : ContDiff ℝ 2 F :=
    field_contDiff.comp ((rellichHorizontalPoint.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hD : DifferentiableAt ℝ F (p,r) := hDF.differentiable (by norm_num) _
  have hAxis : HasDerivAt (fun z : ℝ ↦ (p,z)) (cartAxis 2) r :=
    (hasDerivAt_const r p).prodMk (hasDerivAt_id r)
  have hD2 : (fderiv ℝ F (p,r)) (cartAxis 2) = fieldVertical x r :=
    (hD.hasFDerivAt.comp_hasDerivAt r hAxis).unique (field_vertical x r)
  have hM : m 2 = a * fieldVertical x r := by
    change a * fderiv ℝ F (p,r) (cartAxis 2) = _
    rw [hD2]
  have hLow : (1/16:ℝ) ≤ a := flat_alpha_lower data hp
  have hVert : (1/8:ℝ) ≤ fieldVertical x r := hRootV x
  calc
    _ = (1/16 : ℝ) * (1/8 : ℝ) := by norm_num
    _ ≤ a * fieldVertical x r := mul_le_mul hLow hVert (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/16).trans hLow)
    _ ≤ ‖m‖ := by rw [← hM]; exact (le_abs_self _).trans (PiLp.norm_apply_le m 2)

private theorem r42_oriented_core_coord {p : Phase} (hp : p ∈ r42MarkedCore) :
    |(rellichHorizontalPoint (r42MarkedShift+p)) 0| ≤ (Certificate.d:ℝ) ∧
    |(rellichHorizontalPoint (r42MarkedShift+p)) 1| ≤ (Certificate.d:ℝ) := by
  have h := mem_preimage.mp hp
  exact ⟨abs_le.mpr h.1, abs_le.mpr h.2⟩

private theorem r42_oriented_core_plate_norm {p : Phase} (hp : p ∈ r42MarkedCore) :
    ‖r42Plate (rellichHorizontalPoint (r42MarkedShift+p))‖ ≤ (355/1000:ℝ) := by
  obtain ⟨h₀,h₁⟩ := r42_oriented_core_coord hp
  rw [r42Plate_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hC : (0:ℝ) ≤ Certificate.d := (abs_nonneg _).trans h₀
  have h₀' := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₀' h₁'
  exact (add_le_add h₀' h₁').trans (by norm_num [Certificate.d,Certificate.a,Certificate.w])

private theorem r42_oriented_core_subset_plateau : r42MarkedCore ⊆ r42RimPlateau := by
  intro p hp
  obtain ⟨h₀,h₁⟩ := r42_oriented_core_coord hp
  have he₀ : (rellichHorizontalPoint (r42MarkedShift+p)) 0 = p.1-3/10 := by
    change (-3/10:ℝ)+p.1 = _
    ring
  have he₁ : (rellichHorizontalPoint (r42MarkedShift+p)) 1 = p.2-3/10 := by
    change (-3/10:ℝ)+p.2 = _
    ring
  rw [he₀] at h₀
  rw [he₁] at h₁
  have hD : (Certificate.d:ℝ) ≤ 51/200 := by norm_num [Certificate.d,Certificate.a,Certificate.w]
  exact ⟨h₀.trans hD,h₁.trans hD⟩

private theorem r42_oriented_graphJacobian_shift (f : Phase → ℝ) (s p : Phase) :
    rellichGraphJacobian (fun q ↦ f (s+q)) p = rellichGraphJacobian f (s+p) := by
  simp only [rellichGraphJacobian, rellichSlopeSq, fderiv_comp_add_left]

private theorem r42_oriented_graphJacobian_measurable (f : Phase → ℝ) :
    Measurable (rellichGraphJacobian f) := by
  apply Real.continuous_sqrt.measurable.comp
  unfold rellichSlopeSq
  exact measurable_const.add
    (((measurable_fderiv_apply_const ℝ f (1,0)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ f (0,1)).pow_const 2))

/-- The true normalized serial Radon–Nikodym density on the rounded graph
parametrized by the shifted marked coordinates. -/
def r42SerialMarkedDensity {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ) (p : Phase) : ℝ :=
  let Q := serialPlacement (taperRoot d) n
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
    rellichHorizontalPoint
  unitSiteDensity B Q lam (n+1) (r42TranslatedCartesianChart r42MarkedShift (p,P p))

/-- Weighted pre-period mass and entropy comparison on the actual strict
core. The named hypothesis identifies the true physical RN density with
its one-sided derivative in the rotated site chart. -/
theorem r42_actual_oriented_serial_core_entropy {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hRN :
      let Q := serialPlacement (taperRoot d) n
      let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint
      let K := rellichGraphCap P (3/5) (1/10)
      let U := r42ChartPotential Q (stage B 1 (n+1)) (octadicScale Q.exponent*lam) ∘
        r42TranslatedCartesianChart r42MarkedShift
      ∀ᵐ p ∂volume.restrict r42MarkedCore, r42SerialMarkedDensity d B n lam p =
        ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) :
    let Q := serialPlacement (taperRoot d) n
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let r := fun p ↦ taperRoot d (rellichHorizontalPoint (r42MarkedShift+p))
    let q := r42SerialMarkedDensity d B n lam
    let model := fun p ↦ ‖r42ModelFluxVectorOf (r42ChartOddOld Q (stage B 1 n) lam) d
      (r42MarkedShift+p)‖
    let J := rellichGraphJacobian P
    let J₀ := rellichGraphJacobian r
    |∫ p in r42MarkedCore, J p*q p - J₀ p*model p| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ p in r42MarkedCore, J p*fluxEntropy (q p) - J₀ p*fluxEntropy (model p)| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  let Q := serialPlacement (taperRoot d) n
  let s := r42MarkedShift
  let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  let r := fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))
  let q := r42SerialMarkedDensity d B n lam
  let model := fun p ↦ ‖r42ModelFluxVectorOf (r42ChartOddOld Q (stage B 1 n) lam) d (s+p)‖
  let J := rellichGraphJacobian P
  let J₀ := rellichGraphJacobian r
  let μ := volume.restrict r42MarkedCore
  have hAS : r42MarkedCore ⊆ rellichSquare (3/5) :=
    fun p hp ↦ (r42MarkedCore_subset_traceWindow d hp).2
  have hSfinite := (isCompact_Icc : IsCompact (rellichSquare (3/5))).measure_ne_top (μ := volume)
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict r42MarkedCore) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (measure_ne_top_of_subset hAS hSfinite)⟩
  have hArea : μ.real univ ≤ 1 := by
    simpa only [μ,measureReal_restrict_apply_univ] using
      (measureReal_mono hAS hSfinite).trans r42MarkedCap_area
  have hC : Continuous (r42TranslatedCartesianChart s : Phase × ℝ → Space) := by
    rw [show (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint from
      funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hP : Continuous P := (r42TranslatedProfile (profile d) _).continuous_height.comp
    rellichHorizontalPoint.continuous
  have hq : AEStronglyMeasurable q μ := by
    have hD := (measurable_serialStageDensity B (n+1)).comp
      (Q.chart.continuous.comp (hC.comp (continuous_id.prodMk hP))).measurable
    exact (hD.div_const lam).aestronglyMeasurable
  have hWin := r42_oriented_core_subset_plateau.trans (r42RimPlateau_subset_traceWindow d)
  obtain ⟨hPos,h₁,h₂,hB,_,_,_⟩ := r42_actual_oriented_serial_plateau_trace_budget d B n hlam
    hRight hT hRootSlope hRootVertical hRise measurableSet_r42MarkedCore hWin hq hRN
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hOld := r42_chartOldProfile_data Q hD hDU hDL hCD hFlat hlam hRight
  have hModel : ∀ᵐ p ∂μ, (1/128:ℝ) ≤ model p ∧ model p ≤ 2048 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_r42MarkedCore, hPos] with p hp h
    exact ⟨flat_model_lower hOld d hRootVertical (r42_oriented_core_plate_norm hp),h.2⟩
  have hm : AEStronglyMeasurable model μ :=
    ((r42_flat_model_flux_norm_measurable (r42ChartOddOld Q (stage B 1 n) lam) d hT).comp
      (continuous_const.add continuous_id : Continuous (s + ·)).measurable).aestronglyMeasurable
  have hJac' := ae_r42_graphJacobian_error d hT hRootSlope hRootVertical hRise ((s + ·) '' r42MarkedCore)
  have hJacShift := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) r42MarkedCore).quasiMeasurePreserving.ae hJac'
  have hPJ : P = fun p ↦ ((profile d).height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    dsimp only [P, Function.comp_apply]
    rw [r42TranslatedProfile_height, map_add]
  have hJac : ∀ᵐ p ∂μ, (0 ≤ J p ∧ J p ≤ 2) ∧ |J p - J₀ p| ≤ (Certificate.J : ℝ) := by
    filter_upwards [hJacShift] with p hp
    change (0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2) ∧
      |rellichGraphJacobian P p - rellichGraphJacobian r p| ≤ _
    rw [hPJ, show r = fun p ↦ (taperRoot d ∘ rellichHorizontalPoint) (s+p) from rfl,
      r42_oriented_graphJacobian_shift, r42_oriented_graphJacobian_shift]
    exact hp
  exact core_trace_bounds hq hm (r42_oriented_graphJacobian_measurable P).aestronglyMeasurable
    (r42_oriented_graphJacobian_measurable r).aestronglyMeasurable h₁ h₂
    (hPos.mono fun _ h ↦ h.1) hModel (hJac.mono fun _ h ↦ h.1)
    (by exact_mod_cast (show 0 < Certificate.Q by decide +kernel))
    (by exact_mod_cast (show 0 ≤ Certificate.J by decide +kernel))
    (hJac.mono fun _ h ↦ h.2) hArea hB

/-- On the literal strict core the positive rotated old coefficient
factors out of the Fourier model without an absolute value. -/
theorem r42_actual_oriented_core_model_formula {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let S := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (S.center + s • r42ChartNormal S)) lam (Ici 0) 0)
    {p : Phase} (hp : p ∈ r42MarkedCore) :
    let S := serialPlacement (taperRoot d) n
    let U := r42ChartOddOld S (stage B 1 n) lam
    let x := rellichHorizontalPoint (r42MarkedShift+p)
    ‖r42ModelFluxVectorOf U d (r42MarkedShift+p)‖ =
      r42Alpha U x * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x))) := by
  let S := serialPlacement (taperRoot d) n
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hOld := r42_chartOldProfile_data S hD hDU hDL hCD hFlat hlam hRight
  obtain ⟨h₀,h₁⟩ := r42_oriented_core_coord hp
  have hStrict : (Certificate.d:ℝ) < core := by
    norm_num [core, Certificate.d, Certificate.a, Certificate.w]
  let U := r42ChartOddOld S (stage B 1 n) lam
  let x := rellichHorizontalPoint (r42MarkedShift+p)
  have hAlpha : 0 ≤ r42Alpha U x :=
    (by norm_num : (0:ℝ) ≤ 1/16).trans (flat_alpha_lower hOld (r42_oriented_core_plate_norm hp))
  change ‖r42ModelFluxVectorOf U d (r42MarkedShift+p)‖ =
    r42Alpha U x * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x)))
  have he := r42_smooth_core_model_norm_eq_of_old (U := U) d
    (h₀.trans_lt hStrict) (h₁.trans_lt hStrict)
  change ‖r42ModelFluxVectorOf U d (r42MarkedShift+p)‖ =
    |r42Alpha U x| * Real.sqrt (Q (scaledPhase x) (T (scaledPhase x))) at he
  rwa [abs_of_nonneg hAlpha] at he

#print axioms r42_actual_oriented_core_model_formula
#print axioms r42_actual_oriented_serial_core_entropy

end

end ABG4.Periodic
