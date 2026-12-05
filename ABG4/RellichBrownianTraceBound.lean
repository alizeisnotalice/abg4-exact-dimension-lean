module

public import ABG4.RellichPhysicalSeams
public import ABG4.RellichTrueGraphSeams
public import ABG4.RellichBrownianLocalExtension

/-!
# Brownian correction on a finite affine graph cap
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set Harmonic
open ABG4.PhysicalStage ABG4.Rellich
open scoped ContDiff Topology

noncomputable section

/-- The original smooth comparison profile minus the outward Brownian
flux potential, in Cartesian coordinates on the cap. -/
def brownianGraphCorrection (D : Set (Ambient 3)) (G : Phase × ℝ → ℝ) :
    Phase × ℝ → ℝ :=
  fun w ↦ G w - planarFluxPotential (n := 2) D (rellichCartesianPoint w)

private theorem eventuallyEq_height_cartesian_affine
    (P : CapProfile) (p : Phase)
    (hp : ∀ s, rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉
      (capProfilePhysicalSeam P s).carrier) :
    ∃ a p₁ p₂ : ℝ, (P.height ∘ rellichHorizontalPoint) =ᶠ[𝓝 p]
      fun q : Phase ↦ a + p₁*q.1 + p₂*q.2 := by
  obtain ⟨i,r,hr,hi⟩ := capProfile_locally_affine_off_physicalSeams P p hp
  let f := P.affineHeight i
  let A := f.linear.toContinuousLinearMap.comp rellichHorizontalPoint
  have hA (q : Phase) : f (rellichHorizontalPoint q) = f 0 + A (1,0)*q.1 + A (0,1)*q.2 := by
    have h := f.map_vadd 0 (rellichHorizontalPoint q)
    change f (rellichHorizontalPoint q + 0) = A q + f 0 at h
    rw [add_zero] at h
    have hq : q = q.1 • ((1,0) : Phase) + q.2 • ((0,1) : Phase) := by ext <;> simp
    have hk := congrArg A hq
    rw [map_add, map_smul, map_smul] at hk
    simp only [smul_eq_mul] at hk
    rw [h,hk]
    ring
  refine ⟨f 0,A (1,0),A (0,1),?_⟩
  have hB : ∀ᶠ q in 𝓝 p, rellichHorizontalPoint q ∈ Metric.ball (rellichHorizontalPoint p) r :=
    (rellichHorizontalPoint.continuous.tendsto p) (Metric.ball_mem_nhds _ hr)
  exact hB.mono fun q hq ↦ (hi hq).trans (hA q)

/-- The one-sided gradient trace of the Brownian correction on the physical
finite affine cap satisfies the R42 estimate under the original volume
budgets and the stated small-radius collar energy limit. -/
theorem capProfile_brownianCorrection_R42_trace_bound_of_collar_leakage
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set (Ambient 3)} {O : Set (Phase × ℝ)}
    {B L M U₁ W F : ℝ} {G ψ : Phase × ℝ → ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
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
    (hWi : IntegrableOn (cartGradSq (brownianGraphCorrection D G))
      (rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M))
    (hFi : IntegrableOn (fun w ↦ (cartLaplacian (brownianGraphCorrection D G) w)^2)
      (rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ))
    (hWb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq (brownianGraphCorrection D G) w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian (brownianGraphCorrection D G) w)^2) ≤ F^2)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hLeak : (capProfileTrueGraphSeams P).Nonempty →
      let H := P.height ∘ rellichHorizontalPoint
      Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
        {w | Metric.infDist (rellichCartesianPoint w) (capProfileTrueGraphSeams P) ≤ 4 * δ j},
          cartGradSq (brownianGraphCorrection D G) w) / δ j) atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (brownianGraphCorrection D G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
  let H := P.height ∘ rellichHorizontalPoint
  let cap := rellichGraphCap H L M
  have hTop (p : Phase) : H p ≤ M := (P.height_nonpos _).trans hM.le
  have hBdry : EqOn (rellichGraphTrace H (brownianGraphCorrection D G))
      (rellichGraphTrace H G) (rellichSquare L) := by
    intro p hp
    have hc : (p,H p) ∈ cap := ⟨hp,le_rfl,hTop p⟩
    have hOutside : rellichCartesianPoint (p,H p) ∉ D :=
      fun h ↦ lt_irrefl (H p) ((hGraph _ (hCap hc)).mp h)
    simp only [rellichGraphTrace,brownianGraphCorrection,
      planarFluxPotential_eq_zero_of_notMem hD hOutside,sub_zero]
  have hLoc (w : Phase × ℝ) (hw : w ∈ cap)
      (hOff : rellichCartesianPoint w ∉ capProfileTrueGraphSeams P) :
      ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧
        V =ᶠ[𝓝[cap] w] brownianGraphCorrection D G := by
    have hNear : ∀ᶠ x in 𝓝 w, x ∈ O := hO.mem_nhds (hCap hw)
    exact exists_contDiffAt_brownianCorrection_eqOn_cap hD hUpper hLower hG.contDiffAt hw
      (hNear.mono hGraph) fun hz ↦ eventuallyEq_height_cartesian_affine P w.1
        ((graph_point_off_capProfileTrueGraphSeams_iff P w.1).mp (by
          have hwEq : w = (w.1,H w.1) := Prod.ext rfl hz
          exact hwEq ▸ hOff))
  have hH := P.continuous_height.comp rellichHorizontalPoint.continuous
  obtain ⟨χ,hχ,hχbd,hLocal',hlim,hSeam⟩ :=
    exists_closed_physical_seam_cutoffs (capProfileTrueGraphSeams P)
      (isClosed_capProfileTrueGraphSeams P) hH L M hψ.continuous hψBounds hWi hδ hδ₀
      hLoc (ae_capProfile_graph_off_trueGraphSeams P _) hLeak
  have hlim' : ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
      Tendsto (fun j ↦ χ j (p,H p)) atTop (𝓝 1) :=
    hlim.mono fun p hp ↦ tendsto_const_nhds.congr' (hp.mono fun _ hj ↦ hj.symm)
  exact capProfile_R42_trace_bound_of_local_extensions P hLip φ hφ hL hψ hW hF
    (fun p _ ↦ hTop p) hψTop hψx hψy hψBounds hψGrad hArea hBdry hTrace
    (hWi.mono_set inter_subset_left) hFi hWb hFb χ hχ (fun j w _ ↦ hχbd j w)
    hLocal' (ae_uniqueDiffWithinAt_capProfile_traceWindow P hLip hM ψ) hlim' hSeam

#print axioms capProfile_brownianCorrection_R42_trace_bound_of_collar_leakage

end
end ABG4.Periodic
