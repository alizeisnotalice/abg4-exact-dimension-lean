module

public import ABG4.RellichR42CenteredCap
public import ABG4.RellichR42ProjectedEntropy

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.PhysicalPotentialCorrection ABG4.PhysicalStage
open ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator ABG4.TaperedGenerator
open Filter Function Harmonic MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The pointwise normalized Brownian-to-model flux defect on the shifted
cap in the actual centered disk. The core model remains in the original
site and is evaluated at the translated horizontal point. -/
theorem ae_r42_centered_actual_flux_model_link
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hM : 0 < M)
    {A : Set Phase} (hA : MeasurableSet A) (hAS : A ⊆ rellichSquare L) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P L M
    (∀ p ∈ A, ‖r42TranslatedCartesianChart s (p,P p)‖ ≤ 46/100) →
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart s
    let v := r42Residual D E o t lam ∘ r42TranslatedCartesianChart s
    ∀ᵐ p ∂volume.restrict A,
      |‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ -
        ‖r42ModelFluxVector D o t lam d (s+p)‖| ≤
        Real.sqrt (cartGradSqWithin K v (p,P p)) +
        ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
  let P₀ := r42TranslatedProfile (profile d) (rellichHorizontalPoint s)
  let P := P₀.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let C := r42TranslatedCartesianChart s
  let U := r42PostSitePotential E o t lam ∘ C
  let v := r42Residual D E o t lam ∘ C
  let F := r42ComparisonField D o t lam ∘ C
  let o₀ := o+t • r42Plate (rellichHorizontalPoint s)
  let O := C ⁻¹' ball 0 (469/1000:ℝ)
  intro _ _ hRadius U' v'
  have hv : v = U-F := by
    funext p
    simp only [v,U,F,Function.comp_apply,Pi.sub_apply,r42Residual,r42PostSitePotential,r42ComparisonField]
    ring
  have hC : Continuous (C : Phase × ℝ → Space) := by
    rw [show (C : Phase × ℝ → Space) = (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint
      from funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hO : IsOpen O := isOpen_ball.preimage hC
  have hShift (p : Phase) : P p = (profile d).height (rellichHorizontalPoint (s+p)) := by
    change P₀.height (rellichHorizontalPoint p) = _
    rw [r42TranslatedProfile_height, map_add]
  have hPhysical (w : Phase × ℝ) :
      o₀+t • rellichCartesianPoint w = o+t • C w := by
    rw [r42TranslatedCartesianChart_eq_add, smul_add, ← add_assoc]
  have hGraph₀ (w : Phase × ℝ) (hw : w ∈ O) :
      rellichCartesianPoint w ∈ r42PostSiteDomain E o₀ t ↔ P w.1 < w.2 := by
    obtain ⟨p,z⟩ := w
    have hDom : rellichCartesianPoint (p,z) ∈ r42PostSiteDomain E o₀ t ↔
        C (p,z) ∈ r42PostSiteDomain E o t := by
      simp only [r42PostSiteDomain, mem_preimage, hPhysical]
    rw [hDom, hGraph (C (p,z)) hw, r42TranslatedCartesianChart_apply,
      ← r42TracePoint_cartesian, r42TracePoint_horizontal, r42TracePoint_normal, hShift]
  have hEqU : (r42PostSitePotential E o₀ t lam ∘ rellichCartesianPoint) = U := by
    funext w
    simp only [U, Function.comp_apply, r42PostSitePotential, hPhysical]
  have hData := r42_siteHarmonicData hE hConn (hUpper.trans hDE) hLower hContE o₀ ht hlam
  have hLip := r42TranslatedProfile_lipschitz (profile d) (rellichHorizontalPoint s)
    (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hUniq : ∀ᵐ p ∂volume.restrict A, UniqueDiffWithinAt ℝ K (p,P p) :=
    ae_restrict_of_ae_restrict_of_subset hAS (ae_uniqueDiffWithinAt_rellichGraphCap
      (hLip.comp rellichHorizontalPoint.lipschitzWith)
      (fun p _ ↦ (P₀.height_nonpos (rellichHorizontalPoint p)).trans_lt hM))
  change ∀ᵐ p ∂volume.restrict A,
    |‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ -
      ‖r42ModelFluxVector D o t lam d (s+p)‖| ≤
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
    change G u = 0 - (r42PostSitePotential E o₀ t lam ∘ rellichCartesianPoint) u at hu
    rw [hEqU] at hu
    rw [Pi.neg_apply, hu, zero_sub, neg_neg]
  have hu : DifferentiableWithinAt ℝ U K w :=
    (hG.differentiableAt (by norm_num)).neg.differentiableWithinAt.congr_of_eventuallyEq_of_mem hGerm' hw
  let w₀ : Phase × ℝ := (s+p,(profile d).height (rellichHorizontalPoint (s+p)))
  have hY : C w = rellichCartesianPoint w₀ := by
    change r42TranslatedCartesianChart s (p,P p) = rellichCartesianPoint w₀
    rw [r42TranslatedCartesianChart_apply, hShift]
  obtain ⟨hc,hcError⟩ := r42_comparison_gradient_model_error hD hUpper
    (fun y hy ↦ hLower y (hDE hy)) hContD ht hlam hOldGeometry hRight
    d hT hRootSlope hRootVertical (s+p) (hY ▸ hRad)
  let F₀ := r42ComparisonField D o t lam ∘ rellichCartesianPoint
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
  have hErrShift : ‖cartDerivativeVector (fderiv ℝ F w) - r42ModelFluxVector D o t lam d (s+p)‖ ≤
      ((2 : ℝ)^33 * epsilon + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    rw [hShiftF, fderiv_comp_add_left, hShiftW]
    exact hcError
  change |‖cartDerivativeVector (fderivWithin ℝ U K w)‖ - ‖r42ModelFluxVector D o t lam d (s+p)‖| ≤
    Real.sqrt (cartGradSqWithin K v w) + _
  rw [hv]
  exact r42_flux_error_of_one_sided_gradients hUnique hu hcShift hErrShift

private theorem r42_graphJacobian_shift (f : Phase → ℝ) (s p : Phase) :
    rellichGraphJacobian (fun q ↦ f (s+q)) p = rellichGraphJacobian f (s+p) := by
  simp only [rellichGraphJacobian, rellichSlopeSq, fderiv_comp_add_left]

private theorem measurable_r42_graphJacobian (f : Phase → ℝ) :
    Measurable (rellichGraphJacobian f) := by
  apply Real.continuous_sqrt.measurable.comp
  unfold rellichSlopeSq
  exact measurable_const.add
    (((measurable_fderiv_apply_const ℝ f (1,0)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ f (0,1)).pow_const 2))

set_option maxHeartbeats 1000000 in
/-- The projected mass and entropy comparison for the literal centered
core. The only flux input identifies a measurable projected density with
the actual one-sided normalized derivative. The smooth model range and
Jacobian perturbation are discharged by their exact physical bounds. -/
theorem r42_actual_centered_projected_core_entropy_of_rellich
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hM : 0 < M)
    {A : Set Phase} (hA : MeasurableSet A) (hAS : A ⊆ rellichSquare L)
    (hArea : volume.real A ≤ 1)
    (hCore : ∀ p ∈ A, |(rellichHorizontalPoint (s+p)) 0| < core ∧
      |(rellichHorizontalPoint (s+p)) 1| < core)
    {new : Phase → ℝ} (hNewMeas : AEStronglyMeasurable new (volume.restrict A)) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P L M
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart s
    let v := r42Residual D E o t lam ∘ r42TranslatedCartesianChart s
    let e := fun p ↦ cartGradSqWithin K v (p,P p)
    (∀ p ∈ A, ‖r42TranslatedCartesianChart s (p,P p)‖ ≤ 46/100) →
    (∀ᵐ p ∂volume.restrict A, new p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    (IntegrableOn e A ∧ (∫ p in A, e p) ≤ (Certificate.sqrtRellich : ℝ)^2) →
    let r := fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))
    let model := fun p ↦ ‖r42ModelFluxVector D o t lam d (s+p)‖
    let J := rellichGraphJacobian P
    let J₀ := rellichGraphJacobian r
    |∫ p in A, J p*new p - J₀ p*model p| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ p in A, J p*fluxEntropy (new p) - J₀ p*fluxEntropy (model p)| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  intro P K U v e hRadius hNewId hTrace r model J J₀
  let μ := volume.restrict A
  have hAfinite : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hAS ((isCompact_Icc : IsCompact (rellichSquare L)).measure_ne_top (μ := volume))
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hAfinite⟩
  have hNew₀ : 0 ≤ᵐ[μ] new := hNewId.mono fun p hp ↦ hp ▸ norm_nonneg _
  have hModel : ∀ᵐ p ∂μ, 1/128 ≤ model p ∧ model p ≤ 2048 := by
    filter_upwards [ae_restrict_mem hA] with p hp
    have hc := hCore p hp
    exact r42_smooth_core_model_norm_bounds hD hUpper (fun y hy ↦ hLower y (hDE hy))
      hContD ht hlam hOldGeometry hRight d hRootVertical hc.1 hc.2
  have hModelMeas : AEStronglyMeasurable model μ :=
    ((r42_model_flux_norm_measurable D o t lam d hT).comp
      (continuous_const.add continuous_id : Continuous (s + ·)).measurable).aestronglyMeasurable
  have hJac' := ae_r42_graphJacobian_error d hT hRootSlope hRootVertical hRise ((s + ·) '' A)
  have hJacShift := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) A).quasiMeasurePreserving.ae hJac'
  have hPJ : P = fun p ↦ ((profile d).height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    dsimp only [P, Function.comp_apply]
    rw [r42TranslatedProfile_height, map_add]
  have hJac : ∀ᵐ p ∂μ, (0 ≤ J p ∧ J p ≤ 2) ∧ |J p - J₀ p| ≤ (Certificate.J : ℝ) := by
    filter_upwards [hJacShift] with p hp
    change (0 ≤ rellichGraphJacobian P p ∧ rellichGraphJacobian P p ≤ 2) ∧
      |rellichGraphJacobian P p - rellichGraphJacobian r p| ≤ _
    rw [hPJ, show r = fun p ↦ (taperRoot d ∘ rellichHorizontalPoint) (s+p) from rfl,
      r42_graphJacobian_shift, r42_graphJacobian_shift]
    exact hp
  have hLink₀ := ae_r42_centered_actual_flux_model_link hD hE hDE hConn hUpper hLower hContD hContE
    ht hlam hOldGeometry hRight d hT hRootSlope hRootVertical hRise hGraph s hM hA hAS hRadius
  have hLink : ∀ᵐ p ∂μ, |new p-model p| ≤ Real.sqrt (e p) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    filter_upwards [hNewId,hLink₀] with p h₁ h₂
    rw [h₁]
    exact h₂
  have he₀ : ∀ᵐ p ∂μ, 0 ≤ e p :=
    Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hArea' : μ.real univ ≤ 1 := by
    simpa only [μ, measureReal_restrict_apply_univ] using hArea
  exact r42_core_entropy_of_rellich_budget hNewMeas hModelMeas
    (measurable_r42_graphJacobian P).aestronglyMeasurable
    (measurable_r42_graphJacobian r).aestronglyMeasurable
    hNew₀ hModel (hJac.mono fun _ hp ↦ hp.1) (hJac.mono fun _ hp ↦ hp.2)
    hTrace.1 he₀ hArea' hTrace.2 hLink

#print axioms r42_actual_centered_projected_core_entropy_of_rellich

set_option maxHeartbeats 1000000 in
/-- The physical pre-period entropy comparison from the literal centered
window. The normalized forcing and bulk and boundary residual quantities
are discharged. The exact projected density can be supplied by the
local face law followed by finite patch gluing. -/
theorem r42_actual_centered_projected_core_entropy
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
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
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hL : 0 ≤ L) (hM : 0 < M)
    {ψ : Phase × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    {A : Set Phase} (hA : MeasurableSet A)
    (hCore : ∀ p ∈ A, |(rellichHorizontalPoint (s+p)) 0| < core ∧
      |(rellichHorizontalPoint (s+p)) 1| < core)
    {new : Phase → ℝ} (hNew : AEStronglyMeasurable new (volume.restrict A)) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P L M
    let U := r42PostSitePotential E o t lam ∘ r42TranslatedCartesianChart s
    (∀ w ∈ K, ‖r42TranslatedCartesianChart s w‖ ≤ 46/100) →
    (∀ w ∈ K, 0 ≤ ψ w ∧ ψ w ≤ 1) →
    (∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ 512) →
    A ⊆ rellichTraceWindow P L ψ →
    (∀ᵐ p ∂volume.restrict A, new p = ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖) →
    let r := fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))
    let model := fun p ↦ ‖r42ModelFluxVector D o t lam d (s+p)‖
    let J := rellichGraphJacobian P
    let J₀ := rellichGraphJacobian r
    |∫ p in A, J p*new p - J₀ p*model p| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ p in A, J p*fluxEntropy (new p) - J₀ p*fluxEntropy (model p)| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  intro P K U hRadius hψBounds hψGrad hAwin hNewId
  have hAS : A ⊆ rellichSquare L := fun p hp ↦ (hAwin hp).2
  have hAreaA : volume.real A ≤ 1 :=
    (measureReal_mono hAS ((isCompact_Icc : IsCompact (rellichSquare L)).measure_ne_top)).trans hArea
  have hBottom (p : Phase) (hp : p ∈ A) : ‖r42TranslatedCartesianChart s (p,P p)‖ ≤ 46/100 :=
    hRadius _ ⟨hAS hp,le_rfl,((r42TranslatedProfile (profile d) _).height_nonpos _).trans hM.le⟩
  obtain ⟨hi,_,_,hB⟩ := r42_actual_centered_site_rellich_trace hD hE hDE hConn hUpper hLower
    hContD hContE hGraft ht hlam hTraceGeometry hOldGeometry hDepth hRight d hT hRootSlope
    hRootVertical hRise hGraph s hL hM hψ hψTop hψx hψy hArea hRadius hψBounds hψGrad
  refine r42_actual_centered_projected_core_entropy_of_rellich hD hE hDE hConn hUpper hLower
    hContD hContE ht hlam hOldGeometry hRight d hT hRootSlope hRootVertical hRise hGraph
    s hM hA hAS hAreaA hCore hNew hBottom hNewId ⟨hi.mono_set hAwin, ?_⟩
  exact (setIntegral_mono_set hi (Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Eventually.of_forall hAwin)).trans hB

#print axioms r42_actual_centered_projected_core_entropy

#print axioms ae_r42_centered_actual_flux_model_link

end

end ABG4.Periodic
