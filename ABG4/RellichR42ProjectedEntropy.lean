module

public import ABG4.RellichR42ModelGradient

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.ReflectedKernel ABG4.Rellich ABG4.TaperedGenerator
open Filter Function Harmonic MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

private theorem r42_model_flux_norm_measurable (D : Set Space) (o : Space) (t lam : ℝ)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) : Measurable (fun p ↦ ‖r42ModelFluxVector D o t lam d p‖) := by
  let F := fun w : Phase × ℝ ↦ field (rellichHorizontalPoint w.1) w.2
  let r := taperRoot d ∘ rellichHorizontalPoint
  let U := r42OddOld D o t lam
  let a := fun p : Phase ↦ r42Alpha U (rellichHorizontalPoint p)
  have ha : Measurable a := by
    change Measurable (fun p : Phase ↦ fderiv ℝ U (r42Plate (rellichHorizontalPoint p)) r42Normal)
    exact (measurable_fderiv_apply_const ℝ U r42Normal).comp
      (r42Plate.continuous.comp rellichHorizontalPoint.continuous).measurable
  have hr := (taperRoot_continuous d hT).comp rellichHorizontalPoint.continuous
  have hPair : Measurable (fun p : Phase ↦ (p,r p)) := (continuous_id.prodMk hr).measurable
  have hRep : (fun p ↦ ‖r42ModelFluxVector D o t lam d p‖) = fun p ↦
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

/-- One measurable projected post-site flux, as identified by the one-sided
physical gradient, satisfies the exact local core mass and entropy budgets.
The input trace energy is the raw normalized Brownian residual energy. -/
theorem r42_actual_projected_core_entropy_of_rellich
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E) (hConn : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    {O : Set (Phase × ℝ)} (hO : IsOpen O)
    (hCap : rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ r42PostSiteDomain E o t ↔
      (profile d).height (rellichHorizontalPoint w.1) < w.2)
    (hM : 0 < M)
    (hBottomRadius : ∀ p ∈ rellichSquare L,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100)
    {A : Set Phase} (hA : MeasurableSet A) (hAS : A ⊆ rellichSquare L)
    (hArea : volume.real A ≤ 1) {new : Phase → ℝ}
    (hNewMeas : AEStronglyMeasurable new (volume.restrict A))
    (hNewId : ∀ᵐ p ∂volume.restrict A,
      let P := (profile d).height ∘ rellichHorizontalPoint
      new p = ‖cartDerivativeVector (fderivWithin ℝ
        (r42PostSitePotential E o t lam ∘ rellichCartesianPoint) (rellichGraphCap P L M) (p,P p))‖)
    (hModelBounds : ∀ᵐ p ∂volume.restrict A,
      1/128 ≤ ‖r42ModelFluxVector D o t lam d p‖ ∧ ‖r42ModelFluxVector D o t lam d p‖ ≤ 2048)
    (hTrace : let P := (profile d).height ∘ rellichHorizontalPoint
      let e := fun p ↦ cartGradSqWithin (rellichGraphCap P L M)
        (r42Residual D E o t lam ∘ rellichCartesianPoint) (p,P p)
      IntegrableOn e A ∧ (∫ p in A, e p) ≤ (Certificate.sqrtRellich : ℝ)^2) :
    let P := (profile d).height ∘ rellichHorizontalPoint
    let R := taperRoot d ∘ rellichHorizontalPoint
    let model := fun p ↦ ‖r42ModelFluxVector D o t lam d p‖
    let J := rellichGraphJacobian P
    let J₀ := rellichGraphJacobian R
    |∫ p in A, J p*new p - J₀ p*model p| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ p in A, J p*fluxEntropy (new p) - J₀ p*fluxEntropy (model p)| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  let P := (profile d).height ∘ rellichHorizontalPoint
  let R := taperRoot d ∘ rellichHorizontalPoint
  let J := rellichGraphJacobian P
  let J₀ := rellichGraphJacobian R
  let model := fun p ↦ ‖r42ModelFluxVector D o t lam d p‖
  let μ := volume.restrict A
  let e := fun p ↦ cartGradSqWithin (rellichGraphCap P L M)
    (r42Residual D E o t lam ∘ rellichCartesianPoint) (p,P p)
  have hAfinite : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hAS ((isCompact_Icc : IsCompact (rellichSquare L)).measure_ne_top (μ := volume))
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hAfinite⟩
  have hNew₀ : 0 ≤ᵐ[μ] new := by
    filter_upwards [hNewId] with p hp
    change 0 ≤ new p
    rw [hp]
    exact norm_nonneg _
  have hJac := ae_r42_graphJacobian_error d hT hRootSlope hRootVertical hRise A
  have hJacMeas (f : Phase → ℝ) : Measurable (rellichGraphJacobian f) := by
    apply Real.continuous_sqrt.measurable.comp
    unfold rellichSlopeSq
    exact measurable_const.add
      (((measurable_fderiv_apply_const ℝ f (1,0)).pow_const 2).add
        ((measurable_fderiv_apply_const ℝ f (0,1)).pow_const 2))
  have hLink₀ := ae_r42_actual_flux_model_link hD hE hDE hConn hUpper hLower hContD hContE
    ht hlam hOldGeometry hRight d hT hRootSlope hRootVertical hRise hO hCap hGraph hM
    hBottomRadius hA hAS
  have hLink : ∀ᵐ p ∂μ, |new p-model p| ≤ Real.sqrt (e p) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2) := by
    filter_upwards [hNewId, hLink₀] with p h₁ h₂
    have heq : new p = ‖cartDerivativeVector (fderivWithin ℝ
        (r42PostSitePotential E o t lam ∘ rellichCartesianPoint) (rellichGraphCap P L M) (p,P p))‖ := h₁
    rw [heq]
    exact h₂
  have he₀ : ∀ᵐ p ∂μ, 0 ≤ e p :=
    Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hArea' : μ.real univ ≤ 1 := by
    simpa only [μ, measureReal_restrict_apply_univ] using hArea
  exact r42_core_entropy_of_rellich_budget hNewMeas
    (r42_model_flux_norm_measurable D o t lam d hT).aestronglyMeasurable
    (hJacMeas P).aestronglyMeasurable (hJacMeas R).aestronglyMeasurable
    hNew₀ hModelBounds (hJac.mono fun _ hp ↦ hp.1) (hJac.mono fun _ hp ↦ hp.2)
    hTrace.1 he₀ hArea' hTrace.2 hLink

#print axioms r42_actual_projected_core_entropy_of_rellich

end
end ABG4.Periodic
