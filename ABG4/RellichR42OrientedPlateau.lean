module

public import ABG4.RellichR42OrientedBulk
public import ABG4.RellichR42RimTrace

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteNearGeometry ABG4.ActualSerialSiteNormalization
open ABG4.MixedPhaseGeometry ABG4.PhysicalEntropyNear ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich
open ABG4.RoundedGenerator ABG4.SixFaces ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

theorem ae_r42_centered_flat_flux_model_link
    {V : Set Space} {U₀ u : Space → ℝ} {L M : ℝ}
    (data : SiteHarmonicData V U₀) (oldData : R42FlatOldSiteData u)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ V ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hM : 0 < M)
    {A : Set Phase} (hA : MeasurableSet A) (hAS : A ⊆ rellichSquare L) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P L M
    (∀ p ∈ A, ‖r42TranslatedCartesianChart s (p,P p)‖ ≤ 46/100) →
    let U := U₀ ∘ r42TranslatedCartesianChart s
    let v := (U₀ - r42FlatComparison u) ∘ r42TranslatedCartesianChart s
    ∀ᵐ p ∂volume.restrict A,
      |‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ -
        ‖r42ModelFluxVectorOf (r42FlatOdd u) d (s+p)‖| ≤
        Real.sqrt (cartGradSqWithin K v (p,P p)) +
        ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
  let P₀ := r42TranslatedProfile (profile d) (rellichHorizontalPoint s)
  let P := P₀.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let C := r42TranslatedCartesianChart s
  let U := U₀ ∘ C
  let v := (U₀ - r42FlatComparison u) ∘ C
  let F := r42FlatComparison u ∘ C
  let a := r42Plate (rellichHorizontalPoint s)
  let Vₛ := (a + ·) ⁻¹' V
  let Uₛ := U₀ ∘ (a + ·)
  let O := C ⁻¹' ball 0 (469/1000:ℝ)
  intro _ _ hRadius U' v'
  have hv : v = U-F := rfl
  have hC : Continuous (C : Phase × ℝ → Space) := by
    rw [show (C : Phase × ℝ → Space) = (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint
      from funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hO : IsOpen O := isOpen_ball.preimage hC
  have hShift (p : Phase) : P p = (profile d).height (rellichHorizontalPoint (s+p)) := by
    change P₀.height (rellichHorizontalPoint p) = _
    rw [r42TranslatedProfile_height, map_add]
  have hChart (w : Phase × ℝ) : a + rellichCartesianPoint w = C w :=
    (r42TranslatedCartesianChart_eq_add s w).symm
  have hGraph₀ (w : Phase × ℝ) (hw : w ∈ O) :
      rellichCartesianPoint w ∈ Vₛ ↔ P w.1 < w.2 := by
    obtain ⟨p,z⟩ := w
    change a + rellichCartesianPoint (p,z) ∈ V ↔ _
    rw [hChart, hGraph (C (p,z)) hw, r42TranslatedCartesianChart_apply,
      ← r42TracePoint_cartesian, r42TracePoint_horizontal, r42TracePoint_normal, hShift]
  have hEqU : Uₛ ∘ rellichCartesianPoint = U := by
    funext w
    exact congrArg U₀ (hChart w)
  have hMap : ContDiff ℝ 3 (fun y : Space ↦ a+y) := contDiff_const.add contDiff_id
  have hOₛ : IsOpen Vₛ := data.isOpen.preimage hMap.continuous
  have hData : SiteHarmonicData Vₛ Uₛ := by
    refine ⟨hOₛ, data.continuous.comp hMap.continuous, ?_,
      data.smooth.comp hMap.contDiffOn (mapsTo_preimage _ _),
      (fun y hy ↦ data.positive (a+y) hy), (fun y hy ↦ data.zero (a+y) hy)⟩
    intro y hy
    have hH := data.harmonic (a+y) hy
    refine ⟨hH.1.comp y (hMap.of_le (by norm_num)).contDiffAt, ?_⟩
    filter_upwards [hOₛ.mem_nhds hy] with x hx
    have hn := (data.harmonic (a+x) hx).2.eq_of_nhds
    have hLap := laplacian_comp_site_dilation (f := U₀) a x one_ne_zero
    change (Δ (fun x : Space ↦ U₀ (a + x))) x = 0
    simpa only [one_smul, one_pow, one_mul, hn, Pi.zero_apply] using hLap
  have hLip := r42TranslatedProfile_lipschitz (profile d) (rellichHorizontalPoint s)
    (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hUniq : ∀ᵐ p ∂volume.restrict A, UniqueDiffWithinAt ℝ K (p,P p) :=
    ae_restrict_of_ae_restrict_of_subset hAS (ae_uniqueDiffWithinAt_rellichGraphCap
      (hLip.comp rellichHorizontalPoint.lipschitzWith)
      (fun p _ ↦ (P₀.height_nonpos (rellichHorizontalPoint p)).trans_lt hM))
  change ∀ᵐ p ∂volume.restrict A,
    |‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ -
      ‖r42ModelFluxVectorOf (r42FlatOdd u) d (s+p)‖| ≤
      Real.sqrt (cartGradSqWithin K v (p,P p)) + _
  filter_upwards [ae_restrict_mem hA, hUniq, ae_capProfile_graph_off_trueGraphSeams P₀ A]
    with p hp hUnique hOff
  let w : Phase × ℝ := (p,P p)
  have hw : w ∈ K := ⟨hAS hp,le_rfl,(P₀.height_nonpos _).trans hM.le⟩
  have hRad : ‖C w‖ ≤ 47/100 := (hRadius p hp).trans (by norm_num)
  have hwO : w ∈ O := by
    change C w ∈ ball 0 (469/1000:ℝ)
    rw [mem_ball,dist_zero_right]
    exact (hRadius p hp).trans_lt (by norm_num)
  have hNear : ∀ᶠ w' in 𝓝 w, w' ∈ O := hO.mem_nhds hwO
  obtain ⟨G,hG,hGerm⟩ := exists_contDiffAt_siteCorrection_eqOn_cap hData
    (G := fun _ ↦ 0) contDiffAt_const hw (hNear.mono hGraph₀) fun _ ↦
      site_eventuallyEq_height_cartesian_affine P₀ p
        ((graph_point_off_capProfileTrueGraphSeams_iff P₀ p).mp hOff)
  have hGerm' : U =ᶠ[𝓝[K] w] -G := by
    filter_upwards [hGerm] with u hu
    change G u = 0 - (Uₛ ∘ rellichCartesianPoint) u at hu
    rw [hEqU] at hu
    rw [Pi.neg_apply, hu, zero_sub, neg_neg]
  have hu : DifferentiableWithinAt ℝ U K w :=
    (hG.differentiableAt (by norm_num)).neg.differentiableWithinAt.congr_of_eventuallyEq_of_mem hGerm' hw
  let w₀ : Phase × ℝ := (s+p,(profile d).height (rellichHorizontalPoint (s+p)))
  have hY : C w = rellichCartesianPoint w₀ := by
    change r42TranslatedCartesianChart s (p,P p) = rellichCartesianPoint w₀
    rw [r42TranslatedCartesianChart_apply, hShift]
  obtain ⟨hZ,hReg⟩ := oldData.trace_regular
  obtain ⟨hc,hcError⟩ := r42_comparison_gradient_model_error_of_old hZ hReg
    (fun _ hx ↦ oldData.alpha_abs_le hx) d hT hRootSlope hRootVertical (s+p) (hY ▸ hRad)
  let F₀ := r42FlatComparison u ∘ rellichCartesianPoint
  have hShiftF : F = fun z : Phase × ℝ ↦ F₀ ((s,0)+z) := by
    funext z
    obtain ⟨x,r⟩ := z
    simp only [F,F₀,Function.comp_apply,C,r42TranslatedCartesianChart_apply,Prod.mk_add_mk,zero_add]
  have hShiftW : (s,0)+w = w₀ := by
    change (s,0)+(p,P p) = w₀
    rw [Prod.mk_add_mk, zero_add, hShift]
  have hcShift : DifferentiableAt ℝ F w := by
    rw [hShiftF, differentiableAt_comp_add_left, hShiftW]
    exact hc
  have hErrShift : ‖cartDerivativeVector (fderiv ℝ F w) - r42ModelFluxVectorOf (r42FlatOdd u) d (s+p)‖ ≤
      ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    rw [hShiftF, fderiv_comp_add_left, hShiftW]
    exact hcError
  change |‖cartDerivativeVector (fderivWithin ℝ U K w)‖ - ‖r42ModelFluxVectorOf (r42FlatOdd u) d (s+p)‖| ≤
    Real.sqrt (cartGradSqWithin K v w) + _
  rw [hv]
  exact r42_flux_error_of_one_sided_gradients hUnique hu hcShift hErrShift

theorem r42_flat_model_flux_norm_measurable (U : Space → ℝ)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) : Measurable (fun p ↦ ‖r42ModelFluxVectorOf U d p‖) := by
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let r := taperRoot d ∘ rellichHorizontalPoint
  let a := fun p : Phase ↦ r42Alpha U (rellichHorizontalPoint p)
  have ha : Measurable a := by
    change Measurable (fun p : Phase ↦ fderiv ℝ U (r42Plate (rellichHorizontalPoint p)) r42Normal)
    exact (measurable_fderiv_apply_const ℝ U r42Normal).comp
      (r42Plate.continuous.comp rellichHorizontalPoint.continuous).measurable
  have hr := (taperRoot_continuous d hT).comp rellichHorizontalPoint.continuous
  have hPair : Measurable (fun p : Phase ↦ (p,r p)) := (continuous_id.prodMk hr).measurable
  have hRep : (fun p ↦ ‖r42ModelFluxVectorOf U d p‖) = fun p ↦
      Real.sqrt (∑ i : Fin 3, (a p * fderiv ℝ F (p,r p) (cartAxis i))^2) := by
    funext p
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ‖(a p • fderiv ℝ F (p,r p)) (cartAxis i)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, smul_apply, smul_eq_mul]
  rw [hRep]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum Finset.univ
    fun i _ ↦ (ha.mul ((measurable_fderiv_apply_const ℝ F (cartAxis i)).comp hPair)).pow_const 2)

theorem r42_flat_model_flux_le_on_window
    {u : Space → ℝ} (oldData : R42FlatOldSiteData u)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (p : Phase)
    (hR : ‖r42Plate (rellichHorizontalPoint p)‖ ≤ 47/100) :
    ‖r42ModelFluxVectorOf (r42FlatOdd u) d p‖ ≤ 2048 := by
  let x := rellichHorizontalPoint p
  let r := taperRoot d x
  let G := r42AmbientTaperedField
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let a := r42Alpha (r42FlatOdd u) x
  let w := (p,r)
  let y := rellichCartesianPoint w
  have hEq : F = G ∘ rellichCartesianPoint := by
    ext ⟨u,z⟩
    change field (rellichHorizontalPoint u) z = r42AmbientTaperedField (rellichCartesianPoint (u,z))
    rw [← r42TracePoint_cartesian, r42AmbientTaperedField,
      r42TracePoint_horizontal, r42TracePoint_normal]
  have hDepth : -2*epsilon ≤ y 2 := (taperRoot_depth d x).1
  have hG := contDiff_r42AmbientTaperedField.differentiable (by norm_num) y
  have hv : ‖cartDerivativeVector (fderiv ℝ F w)‖^2 = cartGradSq F w := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hEq, cartGradSq_comp_cartesianPoint_eq_norm_gradient_at hG] at hv
  have hyGrad : ‖∇ r42AmbientTaperedField y‖ = ‖fderiv ℝ r42AmbientTaperedField y‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  change _ = ‖∇ r42AmbientTaperedField y‖^2 at hv
  rw [hyGrad] at hv
  have hV : ‖cartDerivativeVector (fderiv ℝ F w)‖ ≤ 16 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [hEq,hv]
    exact pow_le_pow_left₀ (norm_nonneg _) (r42_ambient_tapered_field_fderiv_le y hDepth) 2
  have ha := oldData.alpha_abs_le hR
  have hC : r42ModelFluxVectorOf (r42FlatOdd u) d p = a • cartDerivativeVector (fderiv ℝ F w) := by
    ext i
    rfl
  rw [hC, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ha hV (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by norm_num)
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


set_option maxHeartbeats 1200000 in
theorem r42_flat_plateau_trace_budget_of_window_budgets
    {V : Set Space} {U₀ u : Space → ℝ}
    (hData : SiteHarmonicData V U₀) (oldData : R42FlatOldSiteData u)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ V ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u)
    (hW : IntegrableOn (fun y ↦ ‖∇ (U₀ - r42FlatComparison u) y‖^2)
        (V ∩ closedBall 0 (46/100:ℝ)) ∧
      (∫ y in V ∩ closedBall 0 (46/100:ℝ), ‖∇ (U₀ - r42FlatComparison u) y‖^2) ≤ (Certificate.W : ℝ))
    (hF : (∫ y in V ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤ (Certificate.forcing : ℝ)^2)
    {A : Set Phase} (hA : MeasurableSet A)
    (hAwin : A ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi)
    {q : Phase → ℝ} (hq : AEStronglyMeasurable q (volume.restrict A)) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := U₀ ∘ r42TranslatedCartesianChart r42MarkedShift
    let model := fun p ↦ ‖r42ModelFluxVectorOf (r42FlatOdd u) d (r42MarkedShift+p)‖
    (∀ᵐ p ∂volume.restrict A, q p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    (∀ᵐ p ∂volume.restrict A, 0 ≤ q p ∧ model p ≤ 2048) ∧
    IntegrableOn (fun p ↦ q p-model p) A ∧ IntegrableOn (fun p ↦ (q p-model p)^2) A ∧
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 ∧
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ (q p)^2) A ∧
    (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 := by
  intro P K U model hqId
  let μ := volume.restrict A
  let e := fun p ↦ cartGradSqWithin K
    ((U₀ - r42FlatComparison u) ∘ r42TranslatedCartesianChart r42MarkedShift) (p,P p)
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
  obtain ⟨hi,_,_,hB⟩ := r42_flat_site_rellich_trace_of_window_budgets hData oldData hG hGerm hW hF
    d hT hRootSlope hRootVertical hRise hGraph r42MarkedShift (by norm_num) (by norm_num) r42RimPsi_contDiff
    (fun p _ ↦ r42RimPsi_top p) r42RimPsi_side_x r42RimPsi_side_y r42MarkedCap_area
    (fun _ hw ↦ r42MarkedCap_radius d hw) (fun w _ ↦ r42RimPsi_bounds w)
    (fun _ hw ↦ r42RimPsi_gradient hw.1.1)
  have he₀ (p : Phase) : 0 ≤ e p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEnergy : (∫ p, e p ∂μ) ≤ (Certificate.sqrtRellich : ℝ)^2 :=
    (setIntegral_mono_set hi (Eventually.of_forall he₀) (Eventually.of_forall hAwin)).trans hB
  have hLink₀ := ae_r42_centered_flat_flux_model_link hData oldData
    d hT hRootSlope hRootVertical hRise hGraph r42MarkedShift
    (by norm_num : (0:ℝ) < 1/10) hA hAS hBottom
  have hLink : ∀ᵐ p ∂μ, |q p-model p| ≤ Real.sqrt (e p) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    filter_upwards [hqId,hLink₀] with p h₁ h₂
    rw [h₁]
    exact h₂
  have hModelMeas : AEStronglyMeasurable model μ :=
    ((r42_flat_model_flux_norm_measurable (r42FlatOdd u) d hT).comp
      (continuous_const.add continuous_id : Continuous (r42MarkedShift + ·)).measurable).aestronglyMeasurable
  have hModelBounds : ∀ᵐ p ∂μ, 0 ≤ model p ∧ model p ≤ 2048 := by
    filter_upwards [ae_restrict_mem hA] with p hp
    exact ⟨norm_nonneg _, r42_flat_model_flux_le_on_window oldData d _ (r42MarkedPlate_norm_le d (hAS hp))⟩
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

theorem r42_actual_oriented_serial_plateau_trace_budget
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d)))
    {A : Set Phase} (hA : MeasurableSet A)
    (hAwin : A ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi)
    {q : Phase → ℝ} (hq : AEStronglyMeasurable q (volume.restrict A)) :
    let Q := serialPlacement (taperRoot d) n
    let D := stage B 1 n
    let E := stage B 1 (n+1)
    let t := octadicScale Q.exponent
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := r42ChartPotential Q E (t*lam) ∘ r42TranslatedCartesianChart r42MarkedShift
    let model := fun p ↦ ‖r42ModelFluxVectorOf (r42ChartOddOld Q D lam) d (r42MarkedShift+p)‖
    (∀ᵐ p ∂volume.restrict A, q p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    (∀ᵐ p ∂volume.restrict A, 0 ≤ q p ∧ model p ≤ 2048) ∧
    IntegrableOn (fun p ↦ q p-model p) A ∧ IntegrableOn (fun p ↦ (q p-model p)^2) A ∧
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 ∧
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ (q p)^2) A ∧
    (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 := by
  let Q := serialPlacement (taperRoot d) n
  let D := stage B 1 n
  let E := stage B 1 (n+1)
  let t := octadicScale Q.exponent
  let V := r42ChartDomain Q E
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨hE,hEC,hEU,hEL,hCE,_⟩ := r42_finite_stage_geometry B 1 (n+1)
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hOld := r42_chartOldProfile_data Q hD hDU hDL hCD hFlat hlam hRight
  have hData : SiteHarmonicData V (r42ChartPotential Q E (t*lam)) :=
    r42_chartPotential_data Q hE hEC hEU hEL hCE (mul_pos (octadicScale_pos Q.exponent) hlam)
  have hGraph (y : Space) (hy : y ∈ ball 0 (469/1000:ℝ)) :
      y ∈ V ↔ (profile d).height (r42Horizontal y) < y 2 :=
    actual_serial_new_unit_domain d B n hy
  obtain ⟨G,hG,hGerm⟩ := hOld.comparison_extension
  have hF := hOld.centered_forcing_budget hData.isOpen d hGraph hGerm
  have hCmp := (r42_actual_serial_orientedComparison d B n hlam hRight).2
  have hW := r42_flat_bulk_energy_of_forcing hData hOld d hT hRootSlope hRootVertical
    hGraph hG hGerm (fun y hy ↦ by
      have hyN : ‖y‖ ≤ 47/100 := by
        exact (show ‖y‖ < (469/1000:ℝ) from by
          simpa only [mem_ball, dist_zero_right] using hy.2).le.trans (by norm_num)
      have hz := (profile_height_depth d (r42Horizontal y)).1.trans ((hGraph y hy.2).mp hy.1).le
      exact hCmp y hy.1 hyN hz) hF
  exact r42_flat_plateau_trace_budget_of_window_budgets hData hOld
    d hT hRootSlope hRootVertical hRise hGraph hG hGerm hW hF hA hAwin hq

/-- Explicit pointwise tapered-model bound on the widened projected window
for any positive physical old-ray normalization. -/
theorem r42_actual_serial_oriented_model_le {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0)
    {p : Phase} (hp : p ∈ rellichSquare (3/5)) :
    let Q := serialPlacement (taperRoot d) n
    ‖r42ModelFluxVectorOf (r42ChartOddOld Q (stage B 1 n) lam) d (r42MarkedShift+p)‖ ≤ 2048 := by
  let Q := serialPlacement (taperRoot d) n
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hOld := r42_chartOldProfile_data Q hD hDU hDL hCD hFlat hlam hRight
  exact r42_flat_model_flux_le_on_window hOld d _ (r42MarkedPlate_norm_le d hp)

#print axioms r42_actual_oriented_serial_plateau_trace_budget
#print axioms r42_actual_serial_oriented_model_le

#print axioms ae_r42_centered_flat_flux_model_link
#print axioms r42_flat_model_flux_le_on_window
#print axioms r42_flat_plateau_trace_budget_of_window_budgets

end

end ABG4.Periodic
