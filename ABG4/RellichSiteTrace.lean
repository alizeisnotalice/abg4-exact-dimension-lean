module

public import ABG4.RellichSiteAnalyticTrace

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

private theorem dropLast_cartCoordinates (x : Space) :
    rellichHorizontalPoint (cartCoordinates x).1 = dropLast x := by
  ext i
  fin_cases i <;> rfl

private theorem exists_rellich_physical_bump {K O : Set Space}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ζ : Space → ℝ, ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      (∀ x, ζ x ∈ Icc 0 1) ∧ (∀ x ∈ K, ζ x = 1) ∧ ∃ C ≥ 0, ∀ x, ‖∇ ζ x‖ ≤ C := by
  obtain ⟨ε,hε,hεO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨ζ,hζ,hζb,hζs,hζ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := ε) (E := K)) hK.isClosed (self_subset_thickening hε K)
  have hζK : tsupport ζ ⊆ cthickening ε K := by
    change closure (support ζ) ⊆ cthickening ε K
    rw [hζs]
    exact closure_thickening_subset_cthickening _ _
  have hζc : HasCompactSupport ζ := hK.cthickening.of_isClosed_subset (isClosed_tsupport ζ) hζK
  have hG : Continuous (∇ ζ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hζ.continuous_fderiv one_ne_zero)
  obtain ⟨C,hCb⟩ := hζc.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨ζ,hζ,hζc,hζK.trans hεO,fun x ↦ hζb (mem_range_self x),
    fun x hx ↦ (hζ1 x).mp hx,max 0 C,le_max_left _ _,fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ζ
  · exact (hCb x hx).trans (le_max_right _ _)
  · simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, norm_zero, le_max_iff, le_refl, true_or]

/-- The normalized analytic site potential has the exact marked-cap R42
Rellich bound, with the seam energy derived from the pulled-back potential. -/
theorem capProfile_siteCorrection_R42_trace_bound_of_marked_slopes
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set Space} {U : Space → ℝ} {O : Set (Phase × ℝ)}
    {L M U₁ W F : ℝ} {G ψ : Phase × ℝ → ℝ}
    (data : SiteHarmonicData D U)
    (hO : IsOpen O)
    (hCap : rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ D ↔ P.height (rellichHorizontalPoint w.1) < w.2)
    (hG : ContDiff ℝ 2 G)
    (hL : 0 ≤ L) (hM : 0 < M) (hψ : ContDiff ℝ 1 ψ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hTrace : ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq (P.height ∘ rellichHorizontalPoint) G p ≤ U₁^2)
    (hWb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq (siteGraphCorrection U G) w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian G w)^2) ≤ F^2) :
    let H := P.height ∘ rellichHorizontalPoint
    let A := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (siteGraphCorrection U G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) A ∧
      (∫ p in A, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in A, q p) ≤ R := by
  let H := P.height ∘ rellichHorizontalPoint
  let K := cartCoordinates ⁻¹' rellichGraphCap H L M
  let O₁ := cartCoordinates ⁻¹' O
  have hH : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hK : IsCompact K := rellichCartesianChart.isCompact_preimage.mpr
    (isCompact_rellichGraphCap hH L M)
  have hO₁ : IsOpen O₁ := hO.preimage cartCoordinates.continuous
  have hKO : K ⊆ O₁ := fun _ hx ↦ hCap hx
  obtain ⟨ζ,hζ,hζc,hζO,hζb,hζK,C,hC,hζgrad⟩ :=
    exists_rellich_physical_bump hK hO₁ hKO
  have hGraph₁ (x : Space) (hx : x ∈ O₁) :
      x ∈ D ↔ P.height (dropLast x) < planarHeight (n := 2) x := by
    have hz : (cartCoordinates x).2 = planarHeight (n := 2) x := by
      rw [cartCoordinates_apply,planarHeight]
      rfl
    simpa only [rellichCartesianPoint_cartCoordinates,dropLast_cartCoordinates,hz] using
      (hGraph (cartCoordinates x) hx)
  let δ (j : ℕ) := (j + 1 : ℝ)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hδ₀ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    dsimp [δ]
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  let op := rellichOpenCap H L M
  let ac := rellichActiveCap H L M ψ
  have hOp (w : Phase × ℝ) (hw : w ∈ op) : rellichCartesianPoint w ∈ D :=
    (hGraph w (hCap (rellichOpenCap_subset H L M hw))).mpr hw.2.1
  have hKD : cartCoordinates ⁻¹' op ⊆ D := by
    intro x hx
    simpa only [rellichCartesianPoint_cartCoordinates] using hOp (cartCoordinates x) hx
  obtain ⟨hWi,hUi⟩ := integrableOn_siteCorrection_and_potential_energy hH data hKD hG
  obtain ⟨_,_,hFi,hForce⟩ := siteGraphCorrection_forcing_on_cap_subset hH data hOp hG
    (K := ac) inter_subset_left
  have hFbd : (∫ w in ac, (cartLaplacian (siteGraphCorrection U G) w)^2) ≤ F^2 :=
    hForce.trans_le hFb
  refine capProfile_siteCorrection_R42_trace_bound_of_collar_leakage
    P hLip φ hφ data hO hCap hGraph hG hL hM hψ hW hF hψTop hψx hψy hψBounds
    hψGrad hArea hTrace hWi hFi hWb hFbd hδ hδ₀ ?_
  intro hNonempty
  let S := capProfileTrueGraphSeams P
  let T (j : ℕ) := {x : Space | infDist x S ≤ 4*δ j}
  have hTm (j : ℕ) : MeasurableSet (T j) :=
    (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const).measurableSet
  have hKm : MeasurableSet (cartCoordinates ⁻¹' op) :=
    (isOpen_rellichOpenCap hH L M).measurableSet.preimage cartCoordinates.continuous.measurable
  have hValue := tendsto_sitePotential_trueSeam_collar_value P hLip hSlope
    data hO₁ hζc hζO hGraph₁ hNonempty
  have hValue' := hValue.comp (tendsto_nhdsWithin_iff.mpr ⟨hδ, Eventually.of_forall hδ₀⟩)
  have hDir := tendsto_sitePotential_collar_gradient_of_value data (S := S) hKm hKD
    hζ hζc hζb (fun x hx ↦ hζK x (rellichOpenCap_subset H L M hx)) hC hζgrad hδ₀ hδ₁ hValue'
  exact tendsto_siteCorrection_collar_leakage hH data hKD hG hWi hUi
    T hTm hδ₀ (tendsto_trueGraphSeam_cartesian_volume_div P L M hNonempty hδ₀ hδ) hDir

#print axioms capProfile_siteCorrection_R42_trace_bound_of_marked_slopes

end
end ABG4.Periodic
