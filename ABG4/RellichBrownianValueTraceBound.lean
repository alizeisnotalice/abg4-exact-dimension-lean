module

public import ABG4.RellichBrownianCollarTransfer
public import ABG4.RellichBrownianForcing
public import ABG4.RellichSeamTubeGeometry
public import ABG4.RellichCollarTest

/-!
# The Brownian Rellich trace estimate from a collar squared-value limit
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Rellich
open scoped ContDiff Gradient Topology

noncomputable section

/-- The actual boundary gradient of the Brownian correction obeys the
R42 coefficient on the finite affine cap. The remaining small-scale
input is a squared-value integral little-o of the cubic radius near the
true seams. The forcing budget uses the smooth comparison profile. -/
theorem capProfile_brownianCorrection_R42_trace_bound_of_collar_value
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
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
      (cartLaplacian G w)^2) ≤ F^2)
    {ζ : Space → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζb : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (hζK : ∀ x ∈ cartCoordinates ⁻¹' rellichOpenCap (P.height ∘ rellichHorizontalPoint) L M,
      ζ x = 1)
    {C : ℝ} (hC : 0 ≤ C) (hζgrad : ∀ x, ‖∇ ζ x‖ ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hδ₁ : ∀ j, δ j ≤ 1)
    (hValue : (capProfileTrueGraphSeams P).Nonempty →
      Tendsto (fun j ↦ (∫ x in tsupport ζ ∩
        {x | infDist x (capProfileTrueGraphSeams P) ≤ 16*δ j},
          (planarFluxPotential (n := 2) D x)^2) / (δ j)^3) atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (brownianGraphCorrection D G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
  let H := P.height ∘ rellichHorizontalPoint
  let op := rellichOpenCap H L M
  let K := cartCoordinates ⁻¹' op
  let a := rellichActiveCap H L M ψ
  let S := capProfileTrueGraphSeams P
  have hH : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hQD (w : Phase × ℝ) (hw : w ∈ op) : rellichCartesianPoint w ∈ D :=
    (hGraph w (hCap (rellichOpenCap_subset H L M hw))).mpr hw.2.1
  have hKD : K ⊆ D := by
    intro x hx
    simpa only [rellichCartesianPoint_cartCoordinates] using hQD (cartCoordinates x) hx
  obtain ⟨hWi,hUi⟩ := integrableOn_brownianCorrection_and_potential_energy hH hD hConnected
    hUpper hLower hExterior hKD hG
  obtain ⟨_,_,hFi,hForce⟩ := brownianGraphCorrection_forcing_on_cap_subset hH hD hUpper
    hLower hQD hG (K := a) inter_subset_left
  have hFbd : (∫ w in a, (cartLaplacian (brownianGraphCorrection D G) w)^2) ≤ F^2 :=
    hForce.trans_le hFb
  have hLeak : S.Nonempty → Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
      {w | infDist (rellichCartesianPoint w) S ≤ 4*δ j},
        cartGradSq (brownianGraphCorrection D G) w) / δ j) atTop (𝓝 0) := by
    intro hne
    let T (j : ℕ) := {x : Space | infDist x S ≤ 4*δ j}
    have hTm (j : ℕ) : MeasurableSet (T j) :=
      (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const).measurableSet
    have hKm : MeasurableSet K := (isOpen_rellichOpenCap hH L M).measurableSet.preimage
      cartCoordinates.continuous.measurable
    have hU :=
      tendsto_planarFluxPotential_collar_gradient_of_value hD hConnected hUpper hLower hExterior
        (S := S) hKm hKD hζ hζc hζb hζK hC hζgrad hδ₀ hδ₁ (hValue hne)
    exact tendsto_brownianCorrection_collar_leakage hH hD hUpper hLower hKD hG hWi hUi
      T hTm hδ₀ (tendsto_trueGraphSeam_cartesian_volume_div P L M hne hδ₀ hδ) hU
  exact capProfile_brownianCorrection_R42_trace_bound_of_collar_leakage P hLip φ hφ
    hD hUpper hLower hO hCap hGraph hG hL hM hψ hW hF hψTop hψx hψy hψBounds hψGrad hArea
    hTrace hWi hFi hWb hFbd hδ hδ₀ hLeak

#print axioms capProfile_brownianCorrection_R42_trace_bound_of_collar_value

end
end ABG4.Periodic
