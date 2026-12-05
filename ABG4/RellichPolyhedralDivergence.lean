module

public import ABG4.RellichWeakCapProfile
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace ABG4.Periodic

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem continuous_cappedGraphSection (M : ℝ) {F : Phase × ℝ → ℝ}
    (hF : Continuous F) :
    Continuous (fun w : Phase × ℝ => ∫ z in w.2..M, F (w.1, z)) := by
  let G : (Phase × ℝ) × ℝ → ℝ := fun w =>
    (M - w.1.2) * F (w.1.1, (M - w.1.2) * w.2 + w.1.2)
  have hG : Continuous G := by
    unfold G
    fun_prop
  have hEq (w : Phase × ℝ) : (∫ s in (0 : ℝ)..1, G (w, s)) = ∫ z in w.2..M, F (w.1, z) := by
    simp only [G, intervalIntegral.integral_const_mul]
    simpa only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (fun z => F (w.1, z)) (M - w.2) w.2)
  have hG' : ContDiff ℝ 0 G := contDiff_zero.mpr hG
  simpa [hEq] using (hG'.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)).continuous

/-- The capped graph divergence identity passes to a graph whose smooth approximations
have uniformly bounded heights and derivatives on the base square, with both the heights
and the derivatives converging almost everywhere there. -/
theorem cappedGraphDivergence_integral_eq_flux_of_approximation (L M : ℝ)
    {P : Phase → ℝ} {Pj : ℕ → Phase → ℝ} {U V Z : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hPj : ∀ j, ContDiff ℝ 1 (Pj j))
    (hheight : ∀ᵐ p ∂volume.restrict (Icc ((0, 0) : Phase) (L, L)),
      Tendsto (fun j => Pj j p) atTop (𝓝 (P p)))
    (hslope : ∀ᵐ p ∂volume.restrict (Icc ((0, 0) : Phase) (L, L)),
      Tendsto (fun j => fderiv ℝ (Pj j) p) atTop (𝓝 (fderiv ℝ P p)))
    (hheightBound : ∃ R : ℝ, ∀ j p, p ∈ Icc ((0, 0) : Phase) (L, L) → ‖Pj j p‖ ≤ R)
    (hslopeBound : ∃ R : ℝ, ∀ j p, p ∈ Icc ((0, 0) : Phase) (L, L) → ‖fderiv ℝ (Pj j) p‖ ≤ R)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hU₁ : ∀ v z, U ((L, v), z) = 0 ∧ U ((0, v), z) = 0)
    (hV₂ : ∀ u z, V ((u, L), z) = 0 ∧ V ((u, 0), z) = 0) :
    (∫ p in Icc ((0, 0) : Phase) (L, L), ∫ z in P p..M,
      fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1)) =
      (∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, M)) -
        ∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, P p) -
          fderiv ℝ P p (1, 0) * U (p, P p) - fderiv ℝ P p (0, 1) * V (p, P p) := by
  let K : Set Phase := Icc (0, 0) (L, L)
  let μ : Measure Phase := volume.restrict K
  have hK : IsCompact K := isCompact_Icc
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  let X := Phase × (ℝ × (Phase →L[ℝ] ℝ))
  let wj (j : ℕ) (p : Phase) : X := (p, Pj j p, fderiv ℝ (Pj j) p)
  let w (p : Phase) : X := (p, P p, fderiv ℝ P p)
  have hWj (j : ℕ) : Continuous (wj j) := continuous_id.prodMk
    ((hPj j).continuous.prodMk ((hPj j).continuous_fderiv one_ne_zero))
  have hWlim : ∀ᵐ p ∂μ, Tendsto (fun j => wj j p) atTop (𝓝 (w p)) := by
    filter_upwards [hheight, hslope] with p hp hd
    exact tendsto_const_nhds.prodMk_nhds (hp.prodMk_nhds hd)
  obtain ⟨R, hR⟩ := hheightBound
  obtain ⟨B, hB⟩ := hslopeBound
  let S : Set X := K ×ˢ (closedBall (0 : ℝ) R ×ˢ closedBall (0 : Phase →L[ℝ] ℝ) B)
  have hS : IsCompact S :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hWmem (j : ℕ) : ∀ᵐ p ∂μ, wj j p ∈ S := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with p hp
    exact ⟨hp, by simpa only [mem_closedBall, dist_zero_right] using hR j p hp,
      by simpa only [mem_closedBall, dist_zero_right] using hB j p hp⟩
  have hDCT (H : X → ℝ) (hH : Continuous H) :
      Tendsto (fun j => ∫ p, H (wj j p) ∂μ) atTop (𝓝 (∫ p, H (w p) ∂μ)) := by
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hH.continuousOn
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun j => (hH.comp (hWj j)).aestronglyMeasurable) (integrable_const C)
      (fun j => (hWmem j).mono fun p hp => hC _ hp)
      (hWlim.mono fun p hp => (hH.tendsto (w p)).comp hp)
  let divF : Phase × ℝ → ℝ := fun v =>
    fderiv ℝ U v ((1, 0), 0) + fderiv ℝ V v ((0, 1), 0) + fderiv ℝ Z v ((0, 0), 1)
  let Hvol : X → ℝ := fun v => ∫ z in v.2.1..M, divF (v.1, z)
  let Hflux : X → ℝ := fun v => Z (v.1, v.2.1) -
    v.2.2 (1, 0) * U (v.1, v.2.1) - v.2.2 (0, 1) * V (v.1, v.2.1)
  have hdiv : Continuous divF := by
    have hUd := hU.continuous_fderiv one_ne_zero
    have hVd := hV.continuous_fderiv one_ne_zero
    have hZd := hZ.continuous_fderiv one_ne_zero
    unfold divF
    fun_prop
  have hvol : Continuous Hvol :=
    (continuous_cappedGraphSection M hdiv).comp (continuous_fst.prodMk continuous_snd.fst)
  have hflux : Continuous Hflux := by
    have hUc := hU.continuous
    have hVc := hV.continuous
    have hZc := hZ.continuous
    unfold Hflux
    fun_prop
  have hSmooth (j : ℕ) : (∫ p, Hvol (wj j p) ∂μ) =
      (∫ p, Z (p, M) ∂μ) - ∫ p, Hflux (wj j p) ∂μ :=
    cappedGraphDivergence_integral_eq_flux L M hL (hPj j) hU hV hZ hU₁ hV₂
  have hVolLim := hDCT Hvol hvol
  have hFluxLim := hDCT Hflux hflux
  have hRhs : Tendsto (fun j => (∫ p, Z (p, M) ∂μ) - ∫ p, Hflux (wj j p) ∂μ)
      atTop (𝓝 ((∫ p, Z (p, M) ∂μ) - ∫ p, Hflux (w p) ∂μ)) :=
    tendsto_const_nhds.sub hFluxLim
  exact tendsto_nhds_unique hVolLim (hRhs.congr' (Eventually.of_forall fun j => (hSmooth j).symm))

open ABG4.PhysicalStage ABG4.Rellich

/-- Volume and flux identity over the actual cap defined by a finite marked affine
profile. The normals are evaluated in the horizontal Cartesian chart. -/
theorem capProfile_cappedGraphDivergence_integral_eq_flux (P : CapProfile)
    (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0))
    (L M : ℝ) {U V Z : Phase × ℝ → ℝ} (hL : 0 ≤ L)
    (hTop : ∀ p ∈ rellichSquare L, P.height (rellichHorizontalPoint p) ≤ M)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hU₁ : ∀ v z, U ((L, v), z) = 0 ∧ U ((0, v), z) = 0)
    (hV₂ : ∀ u z, V ((u, L), z) = 0 ∧ V ((u, 0), z) = 0) :
    (∫ w in rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      fderiv ℝ U w ((1, 0), 0) + fderiv ℝ V w ((0, 1), 0) + fderiv ℝ Z w ((0, 0), 1)) =
      (∫ p in rellichSquare L, Z (p, M)) -
        ∫ p in rellichSquare L, Z (p, (P.height ∘ rellichHorizontalPoint) p) -
          fderiv ℝ (P.height ∘ rellichHorizontalPoint) p (1, 0) *
            U (p, (P.height ∘ rellichHorizontalPoint) p) -
          fderiv ℝ (P.height ∘ rellichHorizontalPoint) p (0, 1) *
            V (p, (P.height ∘ rellichHorizontalPoint) p) := by
  let e := rellichHorizontalPoint
  let T := P.height ∘ e
  let S (j : ℕ) := graphMollify (φ j) P.height
  let Tj (j : ℕ) := S j ∘ e
  let K := rellichSquare L
  let μ : Measure Phase := volume.restrict K
  have hT : Continuous T := P.continuous_height.comp e.continuous
  have hS (j : ℕ) : ContDiff ℝ ∞ (S j) := contDiff_graphMollify (φ j) P.continuous_height
  have hTj (j : ℕ) : ContDiff ℝ 1 (Tj j) := ((hS j).of_le (by simp)).comp e.contDiff
  have hErr (j : ℕ) (p : Phase) : dist (Tj j p) (T p) ≤ (φ j).rOut := by
    simpa only [Tj, T, S, Function.comp_apply, NNReal.coe_one, one_mul] using
      dist_graphMollify_le (φ j) hLip (e p)
  have hHeight : ∀ᵐ p ∂μ, Tendsto (fun j => Tj j p) atTop (𝓝 (T p)) :=
    ae_of_all _ fun p => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => hErr j p) hφ)
  have hSlope : ∀ᵐ p ∂μ, Tendsto (fun j => fderiv ℝ (Tj j) p) atTop (𝓝 (fderiv ℝ T p)) := by
    have hm := measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving
    filter_upwards [ae_restrict_of_ae (hm.ae (hLip.ae_differentiableAt (μ := volume))),
      ae_restrict_of_ae (hm.ae (ae_eventuallyEq_fderiv_graphMollify_capProfile P φ hφ))]
      with p hPdiff hDiffEq
    apply tendsto_const_nhds.congr'
    filter_upwards [hDiffEq] with j hj
    change fderiv ℝ (P.height ∘ e) p = fderiv ℝ (S j ∘ e) p
    rw [fderiv_comp p hPdiff e.differentiableAt, fderiv_comp p
      ((hS j).differentiable (by simp) (e p)) e.differentiableAt]
    congr 1
    exact hj.symm
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hT.continuousOn
  obtain ⟨B, hB⟩ := hφ.bddAbove_range
  have hHeightBound : ∃ R : ℝ, ∀ j p, p ∈ K → ‖Tj j p‖ ≤ R := by
    refine ⟨A + B, fun j p hp => ?_⟩
    have her := hErr j p
    rw [dist_eq_norm] at her
    have hb := hB (mem_range_self j)
    exact (norm_le_norm_sub_add (Tj j p) (T p)).trans (by linarith [hA p hp])
  have hSlopeBound : ∃ R : ℝ, ∀ j p, p ∈ K → ‖fderiv ℝ (Tj j) p‖ ≤ R := by
    refine ⟨‖e‖, fun j p _ => ?_⟩
    simpa using norm_fderiv_le_of_lipschitz (x₀ := p) ℝ
      ((lipschitzWith_graphMollify (φ j) hLip).comp e.lipschitzWith)
  have hUd := hU.continuous_fderiv one_ne_zero
  have hVd := hV.continuous_fderiv one_ne_zero
  have hZd := hZ.continuous_fderiv one_ne_zero
  have hD : Continuous (fun w : Phase × ℝ =>
      fderiv ℝ U w ((1, 0), 0) + fderiv ℝ V w ((0, 1), 0) + fderiv ℝ Z w ((0, 0), 1)) := by
    fun_prop
  rw [integral_rellichGraphCap_eq_iterated hT L M hTop hD]
  exact cappedGraphDivergence_integral_eq_flux_of_approximation L M hL hTj hHeight hSlope
    hHeightBound hSlopeBound hU hV hZ hU₁ hV₂

end ABG4.Periodic
