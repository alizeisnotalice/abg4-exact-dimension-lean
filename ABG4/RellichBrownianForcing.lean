module

public import ABG4.RellichBrownianTraceBound
public import ABG4.RellichCapGeometry

@[expose] public section

namespace ABG4.Periodic

open ABG4.ReflectedKernel Filter Function Harmonic InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

private theorem forcing_cartesianPoint_cartCoordinates (x : Ambient 3) :
    rellichCartesianPoint (cartCoordinates x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem forcing_cartesianPoint_contDiff : ContDiff ℝ 2 rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ 2
      (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

private theorem cartLaplacian_eq_laplacian_of_contDiffAt {v : Phase × ℝ → ℝ}
    (x : Space) (hv : ContDiffAt ℝ 2 v (cartCoordinates x)) :
    cartLaplacian v (cartCoordinates x) = Δ (v ∘ cartCoordinates) x := by
  let K : Set (Phase × ℝ) := {cartCoordinates x}
  obtain ⟨O, hO, hKO, g, hg, hEq⟩ :=
    ABG4.Rellich.exists_contDiff_two_extension_of_localAt (A := univ) (K := K) (v := v)
      isCompact_singleton (by
        intro y hy
        have hyx : y = cartCoordinates x := hy
        subst y
        exact ⟨v, hv, EventuallyEq.rfl⟩)
  have hxO : cartCoordinates x ∈ O := hKO (mem_singleton _)
  have hNear : ∀ᶠ y in 𝓝 (cartCoordinates x), y ∈ O := hO.mem_nhds hxO
  have hV : v =ᶠ[𝓝 (cartCoordinates x)] g :=
    hNear.mono fun y hy => (hEq ⟨mem_univ y, hy⟩).symm
  have hCartLap : cartLaplacian v (cartCoordinates x) = cartLaplacian g (cartCoordinates x) := by
    unfold cartLaplacian
    apply Finset.sum_congr rfl
    intro i _
    have hPartial : cartPartial v i =ᶠ[𝓝 (cartCoordinates x)] cartPartial g i :=
      (hV.fderiv (𝕜 := ℝ)).mono fun y hy =>
        congrArg (fun d : (Phase × ℝ) →L[ℝ] ℝ => d (cartAxis i)) hy
    rw [cartPartial, cartPartial, hPartial.fderiv_eq]
  rw [hCartLap, cartLaplacian_eq_laplacian hg x]
  exact (laplacian_congr_nhds (hV.symm.comp_tendsto
    (cartCoordinates.continuous.tendsto x))).self_of_nhds

/-- Inside the outward domain, the Cartesian forcing of the actual Brownian
correction is the forcing of the smooth comparison profile. -/
theorem cartLaplacian_brownianGraphCorrection_eq_on_domain
    {D : Set (Ambient 3)} {B : ℝ} {G : Phase × ℝ → ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x) (hG : ContDiff ℝ 2 G)
    {w : Phase × ℝ} (hw : rellichCartesianPoint w ∈ D) :
    cartLaplacian (brownianGraphCorrection D G) w = cartLaplacian G w := by
  let x := rellichCartesianPoint w
  let U := planarFluxPotential (n := 2) D
  let v := brownianGraphCorrection D G
  have hx : cartCoordinates x = w := cartCoordinates_rellichCartesianPoint w
  have hU : ContDiffAt ℝ 2 U x :=
    (((contDiffOn_planarFluxPotential hD hUpper hLower).of_le (by simp)) x hw).contDiffAt
      (hD.mem_nhds hw)
  have hUc : ContDiffAt ℝ 2 (U ∘ rellichCartesianPoint) w :=
    hU.comp w forcing_cartesianPoint_contDiff.contDiffAt
  have hv : ContDiffAt ℝ 2 v w := by
    change ContDiffAt ℝ 2 (G - (U ∘ rellichCartesianPoint)) w
    exact hG.contDiffAt.sub hUc
  have hFull : v ∘ cartCoordinates = (G ∘ cartCoordinates) - U := by
    funext y
    simp only [Function.comp_apply, v, brownianGraphCorrection, U, Pi.sub_apply,
      forcing_cartesianPoint_cartCoordinates]
  have hLapU : Δ U x = 0 :=
    ((harmonicOnNhd_planarFluxPotential hD hUpper hLower) x hw).2.self_of_nhds
  have hGc : ContDiffAt ℝ 2 (G ∘ cartCoordinates) x :=
    (hG.comp cartCoordinates.contDiff).contDiffAt
  rw [← hx, cartLaplacian_eq_laplacian_of_contDiffAt x (hx.symm ▸ hv),
    cartLaplacian_eq_laplacian hG x, hFull, hGc.laplacian_sub hU, hLapU, sub_zero]

/-- On any subset of the closed graph cap, in particular the closed or the active
cap, the forcing agrees almost everywhere with that of the smooth profile.
Both the forcing and its square are integrable there. -/
theorem brownianGraphCorrection_forcing_on_cap_subset
    {D : Set (Ambient 3)} {B L M : ℝ} {H : Phase → ℝ} {G : Phase × ℝ → ℝ}
    {K : Set (Phase × ℝ)} (hH : Continuous H) (hD : IsOpen D)
    (hUpper : upperHalfSpace 2 ⊆ D) (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hCap : ∀ w ∈ rellichOpenCap H L M, rellichCartesianPoint w ∈ D)
    (hG : ContDiff ℝ 2 G) (hK : K ⊆ rellichGraphCap H L M) :
    (cartLaplacian (brownianGraphCorrection D G) =ᵐ[volume.restrict K] cartLaplacian G) ∧
    IntegrableOn (cartLaplacian (brownianGraphCorrection D G)) K ∧
    IntegrableOn (fun w => (cartLaplacian (brownianGraphCorrection D G) w)^2) K ∧
    (∫ w in K, (cartLaplacian (brownianGraphCorrection D G) w)^2) =
      ∫ w in K, (cartLaplacian G w)^2 := by
  have hEqCap : cartLaplacian (brownianGraphCorrection D G) =ᵐ[
      volume.restrict (rellichGraphCap H L M)] cartLaplacian G := by
    rw [restrict_rellichGraphCap_eq_open hH L M]
    exact (ae_restrict_mem (isOpen_rellichOpenCap hH L M).measurableSet).mono fun w hw =>
      cartLaplacian_brownianGraphCorrection_eq_on_domain hD hUpper hLower hG (hCap w hw)
  have hEq : cartLaplacian (brownianGraphCorrection D G) =ᵐ[volume.restrict K] cartLaplacian G :=
    ae_mono (Measure.restrict_mono_set volume hK) hEqCap
  have hEqSq : (fun w => (cartLaplacian (brownianGraphCorrection D G) w)^2) =ᵐ[volume.restrict K]
      (fun w => (cartLaplacian G w)^2) :=
    hEq.mono fun w hw => congrArg (fun x : ℝ => x^2) hw
  have hCont : Continuous (cartLaplacian G) := by
    have hG' : ContDiff ℝ (1 + 1) G := hG.of_le (by norm_num)
    unfold cartLaplacian
    apply continuous_finsetSum
    intro i _
    exact (cartPartial_contDiff (n := 0)
      ((cartPartial_contDiff (n := 1) hG' i).of_le (by norm_num)) i).continuous
  have hCompact := isCompact_rellichGraphCap hH L M
  have hInt : IntegrableOn (cartLaplacian G) K :=
    (hCont.continuousOn.integrableOn_compact hCompact).mono_set hK
  have hIntSq : IntegrableOn (fun w => (cartLaplacian G w)^2) K :=
    ((hCont.pow 2).continuousOn.integrableOn_compact hCompact).mono_set hK
  exact ⟨hEq, hInt.congr hEq.symm, hIntSq.congr hEqSq.symm, integral_congr_ae hEqSq⟩

end ABG4.Periodic
