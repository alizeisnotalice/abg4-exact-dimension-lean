module

public import ABG4.RellichR42CenteredForcing

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open ContinuousLinearMap Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

private def r42CartesianLinear : (Phase × ℝ) →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![
      ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ Phase ℝ,
      ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ Phase ℝ,
      ContinuousLinearMap.snd ℝ Phase ℝ]

private theorem r42CartesianLinear_apply (w : Phase × ℝ) : r42CartesianLinear w = rellichCartesianPoint w := by
  ext i
  fin_cases i <;> rfl

private theorem r42CartesianLinear_cartAxis (i : Fin 3) :
    r42CartesianLinear (cartAxis i) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [r42CartesianLinear, cartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- At an interior differentiability point, the Cartesian partial energy
of a site function is its physical Euclidean gradient norm squared. -/
theorem cartGradSq_comp_cartesianPoint_eq_norm_gradient_at {v : Space → ℝ}
    {w : Phase × ℝ} (hv : DifferentiableAt ℝ v (rellichCartesianPoint w)) :
    cartGradSq (v ∘ rellichCartesianPoint) w = ‖∇ v (rellichCartesianPoint w)‖^2 := by
  have hC : rellichCartesianPoint = (r42CartesianLinear : (Phase × ℝ) → Space) :=
    funext (fun w ↦ (r42CartesianLinear_apply w).symm)
  have hf : DifferentiableAt ℝ v (r42CartesianLinear w) := by rwa [r42CartesianLinear_apply]
  rw [hC, EuclideanSpace.real_norm_sq_eq]
  unfold cartGradSq
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun x : ℝ ↦ x ^ 2) ?_
  rw [cartPartial, fderiv_comp w hf r42CartesianLinear.differentiableAt,
    r42CartesianLinear.fderiv, ContinuousLinearMap.comp_apply, r42CartesianLinear_cartAxis,
    ← inner_gradient_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

/-- Transfer the ambient energy ledger to the active Cartesian cap measure.
Only differentiability on the fluid interior is needed. -/
theorem r42_cartesian_l2_energy_of_ambient {v : Space → ℝ}
    {Q : Set Space} {K : Set (Phase × ℝ)} (hKm : MeasurableSet K)
    (hK : ∀ w ∈ K, rellichCartesianPoint w ∈ Q)
    (hv : ∀ w ∈ K, DifferentiableAt ℝ v (rellichCartesianPoint w))
    (hI : IntegrableOn (fun y ↦ ‖∇ v y‖^2) Q) {W : ℝ}
    (hW : (∫ y in Q, ‖∇ v y‖^2) ≤ W) :
    IntegrableOn (cartGradSq (v ∘ rellichCartesianPoint)) K ∧
      (∫ w in K, cartGradSq (v ∘ rellichCartesianPoint) w) ≤ W := by
  let C := r42CartesianMeasurableEquiv
  let f := fun w ↦ ‖∇ v (rellichCartesianPoint w)‖^2
  let g := fun y ↦ ‖∇ v y‖^2
  have heq (y : Space) : f (cartCoordinates y) = g y := by
    change ‖∇ v (C.symm (C y))‖^2 = _
    rw [C.symm_apply_apply]
  have hSub : (cartCoordinates : Space → Phase × ℝ) ⁻¹' K ⊆ Q := by
    intro y hy
    have h := hK (cartCoordinates y) hy
    change C.symm (C y) ∈ Q at h
    simpa only [C.symm_apply_apply] using h
  have hPres : MeasurePreserving (cartCoordinates : Space → Phase × ℝ)
      (volume.restrict ((cartCoordinates : Space → Phase × ℝ) ⁻¹' K))
      (volume.restrict K) :=
    measurePreserving_cartCoordinates.restrict_preimage_emb C.measurableEmbedding K
  have hf : IntegrableOn f K :=
    (hPres.integrable_comp_emb C.measurableEmbedding).mp (by
      exact (hI.mono_set hSub).congr
        (Eventually.of_forall fun y ↦ (heq y).symm))
  have hEq : EqOn (cartGradSq (v ∘ rellichCartesianPoint)) f K :=
    fun w hw ↦ cartGradSq_comp_cartesianPoint_eq_norm_gradient_at (hv w hw)
  refine ⟨(integrableOn_congr_fun hEq hKm).mpr hf, ?_⟩
  calc
    _ = ∫ w in K, f w := setIntegral_congr_fun hKm hEq
    _ = ∫ y in (cartCoordinates : Space → Phase × ℝ) ⁻¹' K, g y := by
      rw [← measurePreserving_cartCoordinates.setIntegral_preimage_emb C.measurableEmbedding f K]
      simp only [heq]
    _ ≤ ∫ y in Q, g y := setIntegral_mono_set hI
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hy ↦ hSub hy)
    _ ≤ _ := hW

/-- The exact site residual is differentiable at every physical interior
point of the comparison window. -/
theorem r42Residual_differentiableAt {D E : Set Space} {o y : Space} {t lam H : ℝ}
    (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hy : y ∈ r42PostSiteDomain E o t)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGerm : G =ᶠ[𝓝 y] r42ComparisonField D o t lam) :
    DifferentiableAt ℝ (r42Residual D E o t lam) y := by
  have hu := ((r42PostSitePotential_contDiffOn_three hE hUpper hLower o t lam y hy).contDiffAt
    ((r42PostSiteDomain_isOpen hE o t).mem_nhds hy)).differentiableAt (by norm_num)
  have hV := hu.sub (hG.differentiable (by norm_num) y)
  apply hV.congr_of_eventuallyEq
  filter_upwards [hGerm] with x hx
  change r42Residual D E o t lam x = r42PostSitePotential E o t lam x - G x
  rw [hx]
  unfold r42Residual r42PostSitePotential r42ComparisonField
  ring

#print axioms cartGradSq_comp_cartesianPoint_eq_norm_gradient_at
#print axioms r42_cartesian_l2_energy_of_ambient
#print axioms r42Residual_differentiableAt

end

end ABG4.Periodic
