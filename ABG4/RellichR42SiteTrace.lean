module

public import ABG4.RellichSiteTrace
public import ABG4.RellichR42CapExtension
public import ABG4.RellichR42PostSitePotential

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich
open ABG4.RoundedGenerator ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

/-- The analytic hypotheses of the translated-cap Rellich bound hold for the
actual normalized post-site Brownian potential. -/
theorem r42_siteHarmonicData
    {E : Set Space} (hE : IsOpen E) (hConnected : IsConnected E)
    (hUpper : upperHalfSpace 2 ⊆ E) {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential E)) (o : Space) {t lam : ℝ}
    (ht : 0 < t) (hlam : 0 < lam) :
    SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam) :=
  ⟨r42PostSiteDomain_isOpen hE o t, r42PostSitePotential_continuous hCont o t lam,
    r42PostSitePotential_harmonic hE hUpper hLower o ht.ne' lam,
    r42PostSitePotential_contDiffOn_three hE hUpper hLower o t lam,
    r42PostSitePotential_positive hE hConnected hUpper hLower o ht hlam,
    r42PostSitePotential_zero hE o t lam⟩

private theorem r42_cartGradSq_agrees_of_germ
    {f g : Phase × ℝ → ℝ} {w : Phase × ℝ} (hg : f =ᶠ[𝓝 w] -g) :
    cartGradSq f w = cartGradSq g w := by
  have hd := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_neg] at hd
  simp only [cartGradSq, cartPartial, hd, neg_apply, neg_sq]

private theorem r42_cartGradSqWithin_agrees_of_germ
    {f g : Phase × ℝ → ℝ} {K : Set (Phase × ℝ)} {w : Phase × ℝ}
    (hw : w ∈ K) (hu : UniqueDiffWithinAt ℝ K w) (hg : f =ᶠ[𝓝[K] w] -g) :
    cartGradSqWithin K f w = cartGradSqWithin K g w := by
  have hd := hg.fderivWithin_eq_of_mem (𝕜 := ℝ) hw
  rw [fderivWithin_neg hu] at hd
  simp only [cartGradSqWithin, hd, neg_apply, neg_sq]

/-- Exact R42 Rellich estimate for the normalized, physically pulled-back
Brownian residual on the marked cap. The bulk input refers to the raw
physical residual and does not depend on an auxiliary smooth extension. -/
theorem r42_actual_site_rellich_trace_of_bulk
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hConnected : IsConnected E) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    {O : Set (Phase × ℝ)} (hO : IsOpen O)
    (hCap : rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ r42PostSiteDomain E o t ↔
      (profile d).height (rellichHorizontalPoint w.1) < w.2)
    (hL : 0 ≤ L) (hM : 0 < M) (hMmax : M + 2*epsilon ≤ 1)
    {ψ : Phase × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hBottomRadius : ∀ p ∈ rellichSquare L,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100)
    (hBall : ∀ w ∈ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M,
      rellichCartesianPoint w ∈ ball 0 (74 / 100))
    (hWb : (∫ w in rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq (r42Residual D E o t lam ∘ rellichCartesianPoint) w) ≤ (Certificate.W : ℝ)) :
    let P := (profile d).height ∘ rellichHorizontalPoint
    let A := rellichTraceWindow P L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap P L M)
      (r42Residual D E o t lam ∘ rellichCartesianPoint) (p,P p)
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian P p * q p) A ∧
      (∫ p in A, rellichGraphJacobian P p * q p) ≤ (Certificate.sqrtRellich : ℝ)^2 ∧
      (∫ p in A, q p) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
  let P := (profile d).height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let B := rellichActiveCap P L M ψ
  let A := rellichTraceWindow P L ψ
  let v := r42Residual D E o t lam ∘ rellichCartesianPoint
  let U := r42PostSitePotential E o t lam
  have hOldLower : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy ↦ hLower y (hDE hy)
  obtain ⟨V,hV,hKV,G,hG,hEq,hTraceValue,hTrace,hForcing⟩ :=
    exists_r42_comparison_full_cap_extension hD hUpper hOldLower hContD ht hlam
      hOldGeometry hRight d hT hRootSlope hRootVertical hRise hM.le hMmax hArea
      hBottomRadius hBall ψ
  have hData : SiteHarmonicData (r42PostSiteDomain E o t) U :=
    r42_siteHarmonicData hE hConnected (hUpper.trans hDE) hLower hContE o ht hlam
  have hEqSite (w : Phase × ℝ) (hw : w ∈ V) :
      siteGraphCorrection U G w = (-v) w := by
    have hh := hEq hw
    change G w = r42ComparisonField D o t lam (rellichCartesianPoint w) at hh
    unfold siteGraphCorrection
    rw [hh]
    simp only [v, Function.comp_apply, Pi.neg_apply, r42Residual, r42ComparisonField, U,
      r42PostSitePotential]
    ring
  have hGerm (w : Phase × ℝ) (hw : w ∈ K) : siteGraphCorrection U G =ᶠ[𝓝 w] -v := by
    have hn : ∀ᶠ z in 𝓝 w, z ∈ V := hV.mem_nhds (hKV hw)
    exact hn.mono hEqSite
  have hBcompact : IsCompact B :=
    (isCompact_rellichGraphCap ((profile d).continuous_height.comp rellichHorizontalPoint.continuous)
      L M).inter_right (isClosed_tsupport ψ)
  have hWb' : (∫ w in B, cartGradSq (siteGraphCorrection U G) w) ≤ (Certificate.W : ℝ) := by
    refine Eq.trans_le ?_ hWb
    apply setIntegral_congr_fun hBcompact.measurableSet
    intro w hw
    exact r42_cartGradSq_agrees_of_germ (hGerm w hw.1)
  have hW₀ : 0 ≤ (Certificate.W : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.W by decide +kernel)
  have hF₀ : 0 ≤ (Certificate.forcing : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.forcing by decide +kernel)
  have hLip := taperedProfile_lipschitz_one_of_rise_budget d hRise
  have hSlope := taperedProfile_affineSlope_le_one_of_rise_budget d hRise
  have hBound := capProfile_siteCorrection_R42_trace_bound_of_marked_slopes (profile d)
    hLip hSlope graphMollifier tendsto_rOut_graphMollifier hData
    hO hCap hGraph hG hL hM hψ hW₀ hF₀ hψTop hψx hψy hψBounds hψGrad hArea
    hTrace hWb' hForcing
  have hAcompact : IsCompact A := by
    have hc : Continuous (fun p : Phase ↦ ψ (p,P p)) :=
      hψ.continuous.comp (continuous_id.prodMk ((profile d).continuous_height.comp
        rellichHorizontalPoint.continuous))
    exact (isCompact_Icc : IsCompact (rellichSquare L)).inter_left (isClosed_eq hc continuous_const)
  let q := fun p : Phase ↦ cartGradSqWithin K (siteGraphCorrection U G) (p,P p)
  let q' := fun p : Phase ↦ cartGradSqWithin K v (p,P p)
  have hTraceEq : q =ᵐ[volume.restrict A] q' := by
    filter_upwards [ae_uniqueDiffWithinAt_capProfile_traceWindow (profile d) hLip hM ψ,
      ae_restrict_mem hAcompact.measurableSet] with p hu hp
    have hpK : (p,P p) ∈ K := ⟨hp.2, le_rfl, ((profile d).height_nonpos _).trans hM.le⟩
    exact r42_cartGradSqWithin_agrees_of_germ hpK hu
      ((hGerm _ hpK).filter_mono nhdsWithin_le_nhds)
  have hWeighted : (fun p ↦ rellichGraphJacobian P p * q p) =ᵐ[volume.restrict A]
      (fun p ↦ rellichGraphJacobian P p * q' p) :=
    hTraceEq.mono fun p hp ↦ congrArg (rellichGraphJacobian P p * ·) hp
  have hConst :
      64 * ((Certificate.U₁ : ℝ)^2 + 512 * (Certificate.W : ℝ) +
        2 * Real.sqrt (Certificate.W : ℝ) * (Certificate.forcing : ℝ)) ≤
          (Certificate.sqrtRellich : ℝ)^2 := by
    obtain ⟨_,_,hSB,_,_,_,_,hWlt,hRlt,_⟩ := Certificate.positive_root_majorants
    have hSB' : 0 ≤ (Certificate.sqrtBulk : ℝ) := by exact_mod_cast hSB.le
    have hWlt' : (Certificate.W : ℝ) ≤ (Certificate.sqrtBulk : ℝ)^2 := by exact_mod_cast hWlt.le
    have hm := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hSB').mpr hWlt') hF₀
    have hRlt' : (Certificate.rellich : ℝ) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
      exact_mod_cast hRlt.le
    refine le_trans ?_ hRlt'
    unfold Certificate.rellich
    push_cast
    norm_num
    linarith only [hm]
  obtain ⟨hqi,hqwi,hqwb,hqb⟩ := hBound
  exact ⟨hqi.congr hTraceEq, hqwi.congr hWeighted,
    (integral_congr_ae hWeighted).symm.trans_le (hqwb.trans hConst),
    (integral_congr_ae hTraceEq).symm.trans_le (hqb.trans hConst)⟩

#print axioms r42_siteHarmonicData
#print axioms r42_actual_site_rellich_trace_of_bulk

end
end ABG4.Periodic
