module

public import ABG4.RellichBrownianSeamValue
public import ABG4.RellichBrownianValueTraceBound
public import ABG4.RellichRoundedFacetSlope
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Brownian Rellich trace bound with the collar estimate proved
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Rellich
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

/-- The genuine Brownian correction on the slope-one marked cap satisfies
the R42 trace bound. Its seam decay and Caccioppoli cutoff follow from the
actual graph chart. -/
theorem capProfile_brownianCorrection_R42_trace_bound_of_marked_slopes
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set (Ambient 3)} {O : Set (Phase × ℝ)}
    {B L M U₁ W F : ℝ} {G ψ : Phase × ℝ → ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3,
        dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ)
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
      cartGradSq (brownianGraphCorrection D G) w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian G w)^2) ≤ F^2) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (brownianGraphCorrection D G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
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
  refine capProfile_brownianCorrection_R42_trace_bound_of_collar_value P hLip φ hφ
    hD hConnected hUpper hLower hExterior hO hCap hGraph hG hL hM hψ hW hF hψTop hψx hψy
    hψBounds hψGrad hArea hTrace hWb hFb hζ hζc hζb
    (fun x hx ↦ hζK x (rellichOpenCap_subset H L M hx)) hC hζgrad hδ hδ₀ hδ₁ ?_
  intro hNonempty
  have hUcont := continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior
  have hValue := tendsto_planarFluxPotential_trueSeam_collar_value P hLip hSlope
    hD hUpper hLower hUcont hO₁ hζc hζO hGraph₁ hNonempty
  exact hValue.comp (tendsto_nhdsWithin_iff.mpr ⟨hδ, Eventually.of_forall hδ₀⟩)

/-- For the actual R42 rounded cap the directed rise certificates supply
both global Lipschitz control and the slope bounds of the marked facets. -/
theorem taperedProfile_brownianCorrection_R42_trace_bound_of_rises
    {T : Phase → ℝ} (d : ABG4.TaperedGenerator.PeriodicGraphData T)
    (hRise : RoundedRiseBudget
      (ABG4.RoundedGenerator.roundedNodeHeight (ABG4.TaperedGenerator.taperRoot d)))
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set (Ambient 3)} {O : Set (Phase × ℝ)}
    {B L M U₁ W F : ℝ} {G ψ : Phase × ℝ → ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3,
        dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ)
    (hO : IsOpen O)
    (hCap : rellichGraphCap ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ D ↔ (ABG4.TaperedGenerator.profile d).height (rellichHorizontalPoint w.1) < w.2)
    (hG : ContDiff ℝ 2 G)
    (hL : 0 ≤ L) (hM : 0 < M) (hψ : ContDiff ℝ 1 ψ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hTrace : ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) G p ≤ U₁^2)
    (hWb : (∫ w in rellichActiveCap ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq (brownianGraphCorrection D G) w) ≤ W)
    (hFb : (∫ w in rellichActiveCap ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian G w)^2) ≤ F^2) :
    let H := (ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (brownianGraphCorrection D G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R :=
  capProfile_brownianCorrection_R42_trace_bound_of_marked_slopes
    (ABG4.TaperedGenerator.profile d)
    (taperedProfile_lipschitz_one_of_rise_budget d hRise)
    (taperedProfile_affineSlope_le_one_of_rise_budget d hRise)
    φ hφ hD hConnected hUpper hLower hExterior hO hCap hGraph hG hL hM hψ hW hF
    hψTop hψx hψy hψBounds hψGrad hArea hTrace hWb hFb

#print axioms capProfile_brownianCorrection_R42_trace_bound_of_marked_slopes
#print axioms taperedProfile_brownianCorrection_R42_trace_bound_of_rises

end
end ABG4.Periodic
