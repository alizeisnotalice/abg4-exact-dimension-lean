module

public import ABG4.RellichSmooth
public import ABG4.RellichWeakPassage
public import ABG4.RellichPolyhedralSlope
public import ABG4.RellichGraphFlatten

/-!
# Weak trace weights for rounded affine graph caps

The weight in the weak trace estimate is the physical graph Jacobian,
computed in projected Cartesian coordinates. The horizontal Cartesian
identification preserves Lebesgue measure.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology
open ABG4.PhysicalStage ABG4.Rellich

noncomputable section

/-- The horizontal Cartesian point, with the Euclidean norm used for the slope. -/
def rellichHorizontalPoint : Phase →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

@[simp] theorem rellichHorizontalPoint_apply (p : Phase) :
    rellichHorizontalPoint p = WithLp.toLp 2 ![p.1,p.2] := by
  ext i
  fin_cases i <;> rfl

theorem measurePreserving_rellichHorizontalPoint : MeasurePreserving rellichHorizontalPoint := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm (@MeasurableEquiv.finTwoArrow ℝ _))
  convert h using 1
  funext p
  rw [rellichHorizontalPoint_apply]
  rfl

/-- The graph slope in the integration theorem equals the squared Euclidean
operator norm of the derivative of the physical height. -/
theorem rellichSlopeSq_comp_horizontalPoint {P : EuclideanSpace ℝ (Fin 2) → ℝ} (p : Phase)
    (hP : DifferentiableAt ℝ P (rellichHorizontalPoint p)) :
    rellichSlopeSq (P ∘ rellichHorizontalPoint) p =
      ‖fderiv ℝ P (rellichHorizontalPoint p)‖^2 := by
  have h0 : rellichHorizontalPoint (1,0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [rellichHorizontalPoint_apply, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  have h1 : rellichHorizontalPoint (0,1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    rw [rellichHorizontalPoint_apply, EuclideanSpace.basisFun_apply]
    ext i
    fin_cases i <;> rfl
  rw [rellichSlopeSq, fderiv_comp p hP rellichHorizontalPoint.differentiableAt,
    rellichHorizontalPoint.fderiv]
  simp only [ContinuousLinearMap.comp_apply, h0, h1]
  let D := fderiv ℝ P (rellichHorizontalPoint p)
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left
    (InnerProductSpace.toDual ℝ _ |>.symm D)
  rw [Fin.sum_univ_two] at h
  have he (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪(InnerProductSpace.toDual ℝ _ |>.symm D), x⟫_ℝ = D x := by
    change ((InnerProductSpace.toDual ℝ _) ((InnerProductSpace.toDual ℝ _).symm D)) x = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simpa only [he, LinearIsometryEquiv.norm_map, D] using h

theorem measurable_rellichGraphJacobian (P : Phase → ℝ) :
    Measurable (rellichGraphJacobian P) := by
  have hF := measurable_fderiv ℝ P
  have hE (e : Phase) : Measurable (fun p ↦ fderiv ℝ P p e) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous).measurable.comp hF
  unfold rellichGraphJacobian rellichSlopeSq
  exact Real.continuous_sqrt.measurable.comp
    (measurable_const.add ((hE (1,0)).pow_const 2 |>.add ((hE (0,1)).pow_const 2)))

private theorem capProfile_ae_differentiableAt (P : CapProfile) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ P.height x := by
  filter_upwards [ae_eventuallyEq_affine_capProfile P] with x hx
  obtain ⟨i, hi⟩ := hx
  let A := (P.affineHeight i).linear.toContinuousLinearMap
  have hAff : (P.affineHeight i : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ A y + P.affineHeight i 0 := by
    funext y
    have h := (P.affineHeight i).map_vadd 0 y
    change P.affineHeight i (y + 0) = A y + P.affineHeight i 0 at h
    simpa only [add_zero] using h
  have hd : DifferentiableAt ℝ (P.affineHeight i) x := by
    rw [hAff]
    exact (A.hasFDerivAt.add_const _).differentiableAt
  exact hd.congr_of_eventuallyEq hi

private theorem rellichGraphJacobian_bounds_of_lipschitz
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hLip : LipschitzWith 1 P)
    (p : Phase) (hDiff : DifferentiableAt ℝ P (rellichHorizontalPoint p)) :
    1 ≤ rellichGraphJacobian (P ∘ rellichHorizontalPoint) p ∧
      rellichGraphJacobian (P ∘ rellichHorizontalPoint) p ≤ 2 := by
  unfold rellichGraphJacobian
  rw [rellichSlopeSq_comp_horizontalPoint p hDiff]
  have hn : ‖fderiv ℝ P (rellichHorizontalPoint p)‖ ≤ 1 := by
    simpa using (norm_fderiv_le_of_lipschitz (x₀ := rellichHorizontalPoint p) ℝ hLip)
  constructor
  · simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right
        (sq_nonneg ‖fderiv ℝ P (rellichHorizontalPoint p)‖) : (1 : ℝ) ≤ _)
  · exact (Real.sqrt_le_iff).2 ⟨by norm_num, by
      nlinarith [norm_nonneg (fderiv ℝ P (rellichHorizontalPoint p))]⟩

/-- The exact Jacobian weights of the smooth mollifications of a finite
marked cap tend to the physical Jacobian, in a common Lebesgue chart.
Outside the null affine coincidence set this convergence is eventually exact. -/
theorem ae_eventuallyEq_capProfile_graphJacobian (P : CapProfile)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    ∀ᵐ p : Phase,
      (fun n ↦ rellichGraphJacobian (graphMollify (φ n) P.height ∘ rellichHorizontalPoint) p)
        =ᶠ[atTop] (fun _ ↦ rellichGraphJacobian (P.height ∘ rellichHorizontalPoint) p) := by
  have hm := measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving
  filter_upwards [hm.ae (capProfile_ae_differentiableAt P),
    hm.ae (ae_eventuallyEq_fderiv_graphMollify_capProfile P φ hφ)] with p hp hEq
  filter_upwards [hEq] with n hn
  have hSmooth : ContDiff ℝ ∞ (graphMollify (φ n) P.height) :=
    contDiff_graphMollify (φ n) P.continuous_height
  unfold rellichGraphJacobian
  rw [rellichSlopeSq_comp_horizontalPoint p
    (hSmooth.differentiable (by simp) (rellichHorizontalPoint p)),
    rellichSlopeSq_comp_horizontalPoint p hp, hn]

/-- Weak trace energy on the actual finite rounded profile, with its
physical weight. The only trace identification input is agreement of
each weak cluster point with the physical one-sided gradient. -/
theorem capProfile_weightedTraceEnergy_le_of_identified_weak_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Phase} (hμ : μ ≪ volume) (P : CapProfile)
    (hCell : ∀ i, LipschitzWith 1 (P.affineHeight i))
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (u : ℕ → Lp E 2 μ) (g : Phase → E) (R : ℕ → ℝ) (r : ℝ)
    (hR : ∀ n, (∫ p, rellichGraphJacobian
      (graphMollify (φ n) P.height ∘ rellichHorizontalPoint) p * ‖u n p‖^2 ∂μ) ≤ R n)
    (hr : Tendsto R atTop (𝓝 r))
    (hIdentify : ∀ (l : Filter ℕ) (_ : l.NeBot) (v : Lp E 2 μ), l ≤ atTop →
      (∀ w : Lp E 2 μ, Tendsto (fun n ↦ ⟪u n,w⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ)) →
      (v : Phase → E) =ᵐ[μ] g) :
    MemLp g 2 μ ∧
      (∫ p, rellichGraphJacobian (P.height ∘ rellichHorizontalPoint) p * ‖g p‖^2 ∂μ) ≤ r ∧
      (∫ p, ‖g p‖^2 ∂μ) ≤ r := by
  let Pₙ := fun n ↦ graphMollify (φ n) P.height
  let J := fun n ↦ rellichGraphJacobian (Pₙ n ∘ rellichHorizontalPoint)
  let J₀ := rellichGraphJacobian (P.height ∘ rellichHorizontalPoint)
  have hLip : LipschitzWith 1 P.height := P.height_lipschitzWith_of_cells hCell
  have hJ (n : ℕ) : ∀ᵐ p ∂μ, 1 ≤ J n p ∧ J n p ≤ 2 := by
    have hSmooth : ContDiff ℝ ∞ (Pₙ n) :=
      contDiff_graphMollify (φ n) P.continuous_height
    exact ae_of_all _ fun p ↦ rellichGraphJacobian_bounds_of_lipschitz
      (lipschitzWith_graphMollify (φ n) hLip) p
      (hSmooth.differentiable (by simp) (rellichHorizontalPoint p))
  have hJ₀ : ∀ᵐ p ∂μ, 1 ≤ J₀ p ∧ J₀ p ≤ 2 := by
    have hp := measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving.ae
      (capProfile_ae_differentiableAt P)
    have hpμ : ∀ᵐ p ∂μ, DifferentiableAt ℝ P.height (rellichHorizontalPoint p) :=
      hμ.ae_le hp
    exact hpμ.mono fun p hp ↦ rellichGraphJacobian_bounds_of_lipschitz hLip p hp
  have hWeight : ∀ᵐ p ∂μ, Tendsto (fun n ↦ J n p) atTop (𝓝 (J₀ p)) := by
    filter_upwards [hμ.ae_le (ae_eventuallyEq_capProfile_graphJacobian P φ hφ)] with p hp
    exact tendsto_const_nhds.congr' hp.symm
  exact ABG4.Rellich.weightedTraceEnergy_le_of_identified_weak_limit u g J J₀ R r 2
    (fun n ↦ (measurable_rellichGraphJacobian _).aestronglyMeasurable)
    (measurable_rellichGraphJacobian _).aestronglyMeasurable hJ hJ₀ hWeight hR hr hIdentify

#print axioms measurePreserving_rellichHorizontalPoint
#print axioms ae_eventuallyEq_capProfile_graphJacobian
#print axioms capProfile_weightedTraceEnergy_le_of_identified_weak_limit


end

end ABG4.Periodic
