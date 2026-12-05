module

public import ABG4.RellichR42FarCapEnergy
public import ABG4.RellichR42CartesianEnergy
public import ABG4.RellichSiteTrace

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

/-- With no comparison field, the physical Rellich estimate turns the
scaled cap energy into the exact squared-flux constant (2^{20}).
The remaining localization hypotheses concern only the chosen polyhedral
chart and its compactly supported vector field. -/
theorem r42_far_cap_zero_trace
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set Space} {U : Space → ℝ} {O : Set (Phase × ℝ)}
    {L M B : ℝ} {ψ : Phase × ℝ → ℝ} (data : SiteHarmonicData D U) (c : Space)
    (hB : 0 ≤ B) (hValue : ∀ x ∈ closedBall c (1/16), U x ≤ B)
    (hO : IsOpen O)
    (hCap : rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ D ↔ P.height (rellichHorizontalPoint w.1) < w.2)
    (hL : 0 ≤ L) (hM : 0 < M) (hψ : ContDiff ℝ 1 ψ)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hActive : ∀ w ∈ rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      rellichCartesianPoint w ∈ closedBall c (3/128)) :
    let H := P.height ∘ rellichHorizontalPoint
    let A := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (siteGraphCorrection U (fun _ ↦ 0)) (p,H p)
    IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) A ∧
      (∫ p in A, rellichGraphJacobian H p * q p) ≤ 2^20*B^2 := by
  let H := P.height ∘ rellichHorizontalPoint
  let K := rellichActiveCap H L M ψ
  let I := rellichOpenCap H L M ∩ tsupport ψ
  have hH : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hIm : MeasurableSet I := (isOpen_rellichOpenCap hH L M).measurableSet.inter (isClosed_tsupport _).measurableSet
  have hIK : I ⊆ K := inter_subset_inter_left _ (rellichOpenCap_subset H L M)
  have hKI : (volume : Measure (Phase × ℝ)).restrict K = volume.restrict I := by
    change volume.restrict (rellichGraphCap H L M ∩ tsupport ψ) =
      volume.restrict (rellichOpenCap H L M ∩ tsupport ψ)
    rw [inter_comm, inter_comm (rellichOpenCap H L M), ← Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet,
      ← Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet, restrict_rellichGraphCap_eq_open hH]
  have hKD : ∀ w ∈ I, rellichCartesianPoint w ∈ D :=
    fun w hw ↦ (hGraph w (hCap (rellichOpenCap_subset H L M hw.1))).2 hw.1.2.1
  obtain ⟨hUi,hUe⟩ := r42_far_cap_energy data c hB hValue
  have hu := r42_cartesian_l2_energy_of_ambient (Q := D ∩ closedBall c (3/128)) hIm
    (fun w hw ↦ ⟨hKD w hw,hActive w (hIK hw)⟩)
    (fun w hw ↦ ((data.smooth _ (hKD w hw)).contDiffAt (data.isOpen.mem_nhds (hKD w hw))).differentiableAt (by norm_num))
    hUi hUe
  have hW : (∫ w in K, cartGradSq (siteGraphCorrection U (fun _ ↦ 0)) w) ≤ 32*B^2 := by
    rw [hKI]
    have hEq : ∀ w, cartGradSq (siteGraphCorrection U (fun _ ↦ 0)) w =
        cartGradSq (U ∘ rellichCartesianPoint) w := by
      intro w
      rw [show siteGraphCorrection U (fun _ ↦ 0) = -(U ∘ rellichCartesianPoint) from
        funext (fun _ ↦ zero_sub _)]
      simp only [cartGradSq, cartPartial, fderiv_neg, neg_apply, neg_sq]
    simp only [hEq]
    exact hu.2
  have hF : (∫ w in K, (cartLaplacian (fun _ ↦ 0) w)^2) ≤ (0:ℝ)^2 := by
    have hz (i : Fin 3) : cartPartial (fun _ ↦ 0) i = (fun _ ↦ 0) := by funext x; simp [cartPartial]
    simp [cartLaplacian, hz]
  obtain ⟨_,hI,hEstimate,_⟩ := capProfile_siteCorrection_R42_trace_bound_of_marked_slopes
    P hLip hSlope φ hφ data hO hCap hGraph (G := fun _ ↦ 0) (U₁ := 0)
    contDiff_const hL hM hψ (by positivity : 0 ≤ 32*B^2) le_rfl hψTop hψx hψy hψBounds
    hψGrad hArea (Eventually.of_forall fun p ↦ by
      have hz : rellichGraphTrace H (fun _ ↦ (0:ℝ)) = (fun _ ↦ 0) := rfl
      change rellichSlopeSq (rellichGraphTrace H (fun _ ↦ 0)) p ≤ (0:ℝ)^2
      rw [hz]
      simp [rellichSlopeSq]) hW hF
  refine ⟨hI,hEstimate.trans_eq ?_⟩
  norm_num
  ring

#print axioms r42_far_cap_zero_trace

end

end ABG4.Periodic
