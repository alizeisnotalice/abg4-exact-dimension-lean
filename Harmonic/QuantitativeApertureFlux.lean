module

public import Harmonic.FluxDoubling
public import Harmonic.GreenOccupation3
public import Harmonic.AffineFaceFlux
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory Filter Metric Set Function
open scoped ENNReal Laplacian Convolution ContDiff Topology

namespace Harmonic

noncomputable section

private abbrev Space := Ambient 3
private abbrev mulCLM := ContinuousLinearMap.mul ℝ ℝ

private theorem fderiv_scalarConvolution_apply {u k : Space → ℝ}
    (hu : LocallyIntegrable u volume) (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (x v : Space) :
    fderiv ℝ (u ⋆[mulCLM, volume] k) x v =
      (u ⋆[mulCLM, volume] (fun y ↦ fderiv ℝ k y v)) x := by
  rw [(hc.hasFDerivAt_convolution_right mulCLM hu hk x).fderiv]
  exact convolution_precompR_apply mulCLM hu (hc.fderiv ℝ)
    (hk.continuous_fderiv one_ne_zero) x v

private theorem laplacian_scalarConvolution {u k : Space → ℝ}
    (hu : LocallyIntegrable u volume) (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    Δ (u ⋆[mulCLM, volume] k) = u ⋆[mulCLM, volume] (Δ k) := by
  funext x
  let b := stdOrthonormalBasis ℝ Space
  have hfirst (v : Space) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ k y v) :=
    (hk.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hcompact (v : Space) : HasCompactSupport (fun y ↦ fderiv ℝ k y v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ ↦ L v) (by simp)
  have hreg : ContDiff ℝ 2 (u ⋆[mulCLM, volume] k) := hc.contDiff_convolution_right mulCLM hu hk
  have hev (f : Space → ℝ) (hf : ContDiff ℝ 2 f) (y v : Space) :
      iteratedFDeriv ℝ 2 f y (fun _ ↦ v) = fderiv ℝ (fun q ↦ fderiv ℝ f q v) y v := by
    rw [iteratedFDeriv_two_apply]
    have h := (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable
      one_ne_zero y
    have h' := h.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    rw [h'.fderiv]
    simp
  have hEval (v : Space) : (fun y ↦ fderiv ℝ (u ⋆[mulCLM, volume] k) y v) =
      u ⋆[mulCLM, volume] (fun y ↦ fderiv ℝ k y v) :=
    funext fun y ↦ fderiv_scalarConvolution_apply hu (hk.of_le (by norm_num)) hc y v
  have hvec (v : Space) : (![v, v] : Fin 2 → Space) = fun _ ↦ v := by
    funext i
    fin_cases i <;> rfl
  have hLHS : (Δ (u ⋆[mulCLM, volume] k)) x =
      ∑ i, (u ⋆[mulCLM, volume] (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ k w (b i)) y (b i))) x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hvec, hev _ hreg, hEval, fderiv_scalarConvolution_apply hu (hfirst _) (hcompact _)]
  rw [hLHS]
  have hLap : (Δ k) = fun y ↦ ∑ i, fderiv ℝ (fun w ↦ fderiv ℝ k w (b i)) y (b i) := by
    funext y
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hvec, hev _ hk]
  rw [hLap]
  simp only [convolution_def, ContinuousLinearMap.mul_apply', Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  exact ((hcompact (b i)).fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ ↦ L (b i))
    (by simp) |>.convolutionExists_right mulCLM hu
      (((hfirst (b i)).continuous_fderiv one_ne_zero).clm_apply continuous_const) x

private def smoothed (φ : ContDiffBump (0 : Space)) (u : Space → ℝ) : Space → ℝ :=
  u ⋆[mulCLM, volume] φ.normed volume

private theorem smoothed_eq_normedConvolution (φ : ContDiffBump (0 : Space)) (u : Space → ℝ) :
    smoothed φ u = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  rw [smoothed, convolution_eq_swap, convolution_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)

private theorem smoothed_nonneg (φ : ContDiffBump (0 : Space)) {u : Space → ℝ}
    (hu : ∀ y, 0 ≤ u y) (x : Space) : 0 ≤ smoothed φ u x := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (hu y) (φ.nonneg_normed _)

private theorem compactBumpChart (φ : ContDiffBump (0 : Space)) (x : Space) :
    HasCompactSupport (fun y ↦ φ.normed volume (x-y)) := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    φ.hasCompactSupport_normed.comp_homeomorph (affineFaceChart (n := 2) x (LinearIsometryEquiv.neg ℝ))

private theorem smoothed_laplacian {u : Space → ℝ} {μ : Measure Space}
    [IsFiniteMeasureOnCompacts μ] (hu : Continuous u)
    (hFlux : ∀ {k : Space → ℝ}, ContDiff ℝ 3 k → HasCompactSupport k →
      (∫ y, k y ∂μ) = ∫ y, (Δ k) y * u y)
    (φ : ContDiffBump (0 : Space)) (x : Space) :
    (Δ (smoothed φ u)) x = ∫ y, φ.normed volume (x-y) ∂μ := by
  let e := affineFaceChart (n := 2) x (LinearIsometryEquiv.neg ℝ)
  let k : Space → ℝ := φ.normed volume
  have hke : ContDiff ℝ 3 (k ∘ e) := φ.contDiff_normed.comp (by
    change ContDiff ℝ 3 (fun y : Space ↦ x + -y)
    fun_prop)
  have h := hFlux hke (by simpa [k, e, Function.comp_def, sub_eq_add_neg] using compactBumpChart φ x)
  change (∫ y, k (x-y) ∂μ) = ∫ y, (Δ (k ∘ e)) y * u y at h
  rw [smoothed, laplacian_scalarConvolution hu.locallyIntegrable φ.contDiff_normed
    φ.hasCompactSupport_normed, h]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change u y * (Δ k) (x-y) = (Δ (k ∘ e)) y * u y
  have hCov := laplacian_comp_affineFaceChart x (LinearIsometryEquiv.neg ℝ) k y
  rw [hCov]
  exact mul_comm _ _

private theorem smoothed_laplacian_mass_bound {u : Space → ℝ} {μ : Measure Space}
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (hu : Continuous u)
    (hL : ∀ x, (Δ (smoothed (φ := φ) u)) x = ∫ y, φ.normed volume (x-y) ∂μ)
    {z : Space} {r R : ℝ} (hRad : R+φ.rOut ≤ r) :
    (∫ x in ball z R, (Δ (smoothed φ u)) x) ≤ μ.real (ball z r) := by
  have hc : Continuous (Δ (smoothed φ u)) := continuous_laplacian_of_contDiff
    (φ.hasCompactSupport_normed.contDiff_convolution_right mulCLM hu.locallyIntegrable φ.contDiff_normed)
  have hnonneg (x : Space) : 0 ≤ (Δ (smoothed φ u)) x := by
    rw [hL]
    exact integral_nonneg fun y ↦ φ.nonneg_normed _
  have hi : IntegrableOn (Δ (smoothed φ u)) (ball z R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hf (x : Space) : Integrable (fun y ↦ φ.normed volume (x-y)) μ :=
    (φ.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (compactBumpChart φ x)
  have hlt : μ (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_le_ofReal_iff (measureReal_nonneg : 0 ≤ μ.real (ball z r)),
    ofReal_measureReal hlt, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnonneg)]
  simp_rw [hL, ofReal_integral_eq_lintegral_ofReal (hf _) (ae_of_all _ fun _ ↦ φ.nonneg_normed _)]
  have hM : Measurable fun p : Space × Space ↦ ENNReal.ofReal (φ.normed volume (p.1-p.2)) :=
    (φ.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap hM.aemeasurable]
  calc
    _ ≤ ∫⁻ y, (ball z r).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ ball z r
      · rw [indicator_of_mem hy]
        calc
          _ ≤ ∫⁻ x : Space, ENNReal.ofReal (φ.normed volume (x-y)) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
          _ = 1 := by
            have hTrans := (measurePreserving_add_right (volume : Measure Space) (-y)).integral_comp
              (Homeomorph.addRight (-y)).measurableEmbedding (φ.normed (volume : Measure Space))
            have hInt : Integrable (fun x : Space ↦ φ.normed volume (x-y)) := by
              have hP := (measurePreserving_add_right (volume : Measure Space) (-y)).integrable_comp_of_integrable
                φ.integrable_normed
              simpa [sub_eq_add_neg, Function.comp_def] using hP
            rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ φ.nonneg_normed _)]
            rw [show (∫ x : Space, φ.normed volume (x-y)) = 1 by
              simpa [sub_eq_add_neg, φ.integral_normed] using hTrans, ENNReal.ofReal_one]
      · rw [indicator_of_notMem hy]
        refine le_of_eq (lintegral_eq_zero_iff' (hM.comp (measurable_id.prodMk measurable_const)).aemeasurable |>.2 ?_)
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        have hSupp : x-y ∉ Function.support (φ.normed volume) := by
          rw [φ.support_normed_eq]
          intro h
          have hxy : dist x y < φ.rOut := by simpa [dist_eq_norm] using h
          exact hy (mem_ball.mpr (by linarith [dist_triangle y x z, dist_comm y x, mem_ball.mp hx]))
        change ENNReal.ofReal (φ.normed volume (x-y)) = 0
        rw [Function.notMem_support.mp hSupp, ENNReal.ofReal_zero]
    _ = _ := by simp [lintegral_indicator isOpen_ball.measurableSet]

private theorem ball_exit_simple_compare {z a b : Space} {r : ℝ} (hr : 0 < r)
    (ha : dist a z ≤ r/4) (hb : dist b z ≤ r/4) :
    harmonicMeasure (ball z (7*r/8)) a ≤ (13 : ℝ≥0∞) • harmonicMeasure (ball z (7*r/8)) b := by
  let V := ball z (7*r/8)
  have hFin (p : Space) (_ : p ∈ V) :=
    euclideanWiener_ae_finiteExit (by decide : 0 < 3) p (isBounded_ball (x := z) (r := 7*r/8))
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  have h₁ := harmonicMeasure_le_mul_of_ball_subset_ball (by decide : 0 < 3) isOpen_ball hS hFin
    (p := a) (q := z) (r := 5*r/8) (R := 7*r/8) (by positivity) (by positivity)
    (ball_subset_ball' (by linarith)) subset_rfl
  have h₂ := harmonicMeasure_le_mul_of_ball_subset_ball (by decide : 0 < 3) isOpen_ball hS hFin
    (p := z) (q := b) (r := 3*r/8) (R := 5*r/8) (by positivity) (by positivity)
    (ball_subset_ball' (by rw [dist_comm]; linarith)) (ball_subset_ball' (by linarith))
  have hRat₁ : (7*r/8)/(5*r/8) = 7/5 := by field_simp
  have hRat₂ : (5*r/8)/(3*r/8) = 5/3 := by field_simp
  rw [hRat₁] at h₁
  rw [hRat₂] at h₂
  change _ ≤ (13 : ℝ≥0∞) * harmonicMeasure V b S
  refine h₁.trans ((mul_le_mul_right h₂ _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  norm_num

private theorem green_exit_pairing_local {z p : Space} {R : ℝ}
    (hp : p ∈ ball z R) {v : Space → ℝ} (hv : ContDiff ℝ 3 v) :
    (∫ x in ball z R, brownianGreen3 (ball z R) p x * (Δ v) x) =
      (∫ y, v y ∂harmonicMeasure (ball z R) p) - v p := by
  let V := ball z R
  let B := ball z (R+1)
  let G := brownianGreen3 V p
  have hFin := euclideanWiener_ae_finiteExit (by decide : 0 < 3) p (isBounded_ball (x := z) (r := R))
  obtain ⟨w,hw,hwc,hEq⟩ := exists_contDiff_compactSupport_eqOn_isCompact
    (K := closedBall z (R+1/2)) (U := B) (isCompact_closedBall _ _) isOpen_ball
    (closedBall_subset_ball (by linarith)) hv.contDiffOn
  have hLarge : closedBall z R ⊆ closedBall z (R+1/2) := closedBall_subset_closedBall (by linarith)
  have hFront : ∀ᵐ x ∂harmonicMeasure V p, x ∈ closedBall z (R+1/2) := by
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl isOpen_ball hp)] with x hx
    exact hLarge (closure_ball_subset_closedBall (frontier_subset_closure hx))
  have hL (x : Space) (hx : x ∈ V) : (Δ v) x = (Δ w) x := by
    have hNb : ∀ᶠ y in 𝓝 x, y ∈ ball z R := isOpen_ball.mem_nhds hx
    exact (InnerProductSpace.laplacian_congr_nhds (hNb.mono fun y hy ↦
      (hEq (hLarge (ball_subset_closedBall hy))).symm)).eq_of_nhds
  calc
    _ = ∫ x in ball z R, G x * (Δ w) x :=
      setIntegral_congr_fun isOpen_ball.measurableSet (fun x hx ↦ by rw [hL x hx])
    _ = ∫ x, G x * (Δ w) x := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero (s := V) ?_
      have hs := ae_brownianGreen3_eq_zero_on_compl (D := V) isOpen_ball p hFin
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet.compl).1 hs] with x hx hn
      simp [G, hx hn]
    _ = _ := by
      rw [(brownianGreen3_distributional_laplacian (D := V) isOpen_ball p hFin hw hwc).2,
        hEq (hLarge (ball_subset_closedBall hp))]
      congr 1
      exact integral_congr_ae (hFront.mono fun _ hx ↦ hEq hx)

/-- In dimension three, a full ball containing opposite near-central
corkscrews carries at least `r/16` times the value at the interior point.
Continuity permits local smooth tests. The Newtonian kernel bounds the
Green pairing at the exterior point because the smoothed flux vanishes
on the smaller exterior ball. -/
theorem planarEntranceMeasure_lower_at_corkscrews {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUp : upperHalfSpace 2 ⊆ D) {H : ℝ} (hBelow : ∀ y ∈ D, -H ≤ planarHeight y)
    (hCont : Continuous (planarFluxPotential D))
    (hSupport : planarEntranceMeasure hD (frontier D)ᶜ = 0) {z a b : Ambient 3} {r : ℝ}
    (hr : 0 < r) (ha : dist a z ≤ r/4) (hb : dist b z ≤ r/4)
    (hExterior : ball b (r/8) ⊆ (closure D)ᶜ) :
    r/16 * planarFluxPotential D a ≤ (planarEntranceMeasure hD).real (ball z r) := by
  let U := planarFluxPotential D
  let μ := planarEntranceMeasure hD
  let V := ball z (7*r/8)
  obtain ⟨hFinCompacts,hFlux⟩ := planarEntranceMeasure_distributionalFlux hD hUp hBelow
  let : IsFiniteMeasureOnCompacts μ := hFinCompacts
  have haV : a ∈ V := mem_ball.mpr (by linarith)
  have hbV : b ∈ V := mem_ball.mpr (by linarith)
  have hExt (x : Space) (hx : x ∈ ball b (r/8)) : U x = 0 :=
    planarFluxPotential_eq_zero_of_notMem hD (fun h ↦ hExterior hx (subset_closure h))
  have hμSupp : ∀ᵐ y ∂μ, y ∈ frontier D :=
    ae_iff.mpr hSupport
  have hFin (p : Space) := euclideanWiener_ae_finiteExit
    (by decide : 0 < 3) p (isBounded_ball (x := z) (r := 7*r/8))
  have hReduce : U a ≤ (16/r) * μ.real (ball z r) →
      r/16 * U a ≤ μ.real (ball z r) := by
    intro h
    calc
      _ ≤ (r/16) * ((16/r) * μ.real (ball z r)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  apply hReduce
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨s,hs,hOsc⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := a)) δ hδ
  let d := min s (r/32)
  have hd : 0 < d := lt_min hs (by positivity)
  let φ : ContDiffBump (0 : Space) := ⟨d/2,d,by positivity,by linarith⟩
  have hφd : φ.rOut ≤ r/32 := min_le_right _ _
  let v := smoothed φ U
  have hv : ContDiff ℝ 3 v := φ.hasCompactSupport_normed.contDiff_convolution_right mulCLM
    hCont.locallyIntegrable φ.contDiff_normed
  have hv0 : ∀ x, 0 ≤ v x := smoothed_nonneg φ (planarFluxPotential_nonneg hD hUp hBelow)
  have hL (x : Space) : (Δ v) x = ∫ y, φ.normed volume (x-y) ∂μ :=
    smoothed_laplacian hCont hFlux φ x
  have hΔ0 : ∀ x, 0 ≤ (Δ v) x := by
    intro x
    rw [hL]
    exact integral_nonneg fun y ↦ φ.nonneg_normed _
  have hsmall : dist (v a) (U a) ≤ δ := by
    dsimp only [v]
    rw [smoothed_eq_normedConvolution]
    apply φ.dist_normed_convolution_le hCont.aestronglyMeasurable
    intro x hx
    exact (hOsc ((mem_ball.mp hx).trans_le (min_le_left _ _))).le
  have hvb : v b = 0 := by
    dsimp only [v]
    rw [smoothed_eq_normedConvolution]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    change φ.normed volume x * U (b-x) = 0
    by_cases hx : x ∈ ball 0 φ.rOut
    · have hx' : b-x ∈ ball b (r/8) := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        have hnx : ‖x‖ < φ.rOut := by simpa [dist_eq_norm] using hx
        linarith
      rw [hExt _ hx', mul_zero]
    · have hx0 : φ.normed (volume : Measure Space) x = 0 :=
        Function.notMem_support.mp (by rwa [φ.support_normed_eq])
      rw [hx0, zero_mul]
  have hΔhole (x : Space) (hx : x ∈ ball b (3*r/32)) : (Δ v) x = 0 := by
    rw [hL]
    refine integral_eq_zero_of_ae (hμSupp.mono fun y hy ↦ ?_)
    apply Function.notMem_support.mp
    rw [φ.support_normed_eq]
    intro hyb
    have hyx : dist y x < φ.rOut := by simpa [dist_comm y x, dist_eq_norm] using hyb
    exact (hExterior (mem_ball.mpr (by linarith [dist_triangle y x b, mem_ball.mp hx])))
      (frontier_subset_closure hy)
  have hVInt : Integrable v (harmonicMeasure V b) := by
    let : IsProbabilityMeasure (harmonicMeasure V b) :=
      harmonicMeasure_isProbabilityMeasure (by decide) b isOpen_ball isBounded_ball
    obtain ⟨M,hM⟩ := (isCompact_closedBall z (7*r/8)).exists_bound_of_continuousOn hv.continuous.continuousOn
    apply Integrable.of_bound hv.continuous.aestronglyMeasurable M
    exact (ae_iff.mpr (harmonicMeasure_frontier_compl isOpen_ball hbV)).mono fun x hx ↦
      hM x (closure_ball_subset_closedBall (frontier_subset_closure hx))
  have hCompare := integral_mono_measure (ball_exit_simple_compare hr ha hb) (ae_of_all _ hv0)
    (hVInt.smul_measure (by norm_num : (13 : ℝ≥0∞) ≠ ⊤))
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofNat] at hCompare
  have hAmean : v a ≤ ∫ y, v y ∂harmonicMeasure V a := by
    have hPair := green_exit_pairing_local haV hv
    have hG := ae_brownianGreen3_nonneg (D := V) isOpen_ball a (hFin a)
    have hN : 0 ≤ ∫ x in V, brownianGreen3 V a x * (Δ v) x :=
      integral_nonneg_of_ae ((ae_restrict_of_ae hG).mono fun x hx ↦ mul_nonneg hx (hΔ0 x))
    linarith only [hPair,hN]
  let C := 8/(3*Real.pi*r)
  have hC : 0 < C := by dsimp [C]; positivity
  have hBmean : (∫ y, v y ∂harmonicMeasure V b) ≤ C * μ.real (ball z r) := by
    have hΔi : IntegrableOn (Δ v) V :=
      ((continuous_laplacian_of_contDiff (hv.of_le (by norm_num))).continuousOn.integrableOn_compact
        (isCompact_closedBall z (7*r/8))).mono_set ball_subset_closedBall
    rw [← sub_zero (∫ y, v y ∂harmonicMeasure V b), ← hvb, ← green_exit_pairing_local hbV hv]
    calc
      _ ≤ ∫ x in V, C * (Δ v) x := by
        apply integral_mono_of_nonneg
          ((ae_restrict_of_ae (ae_brownianGreen3_nonneg (D := V) isOpen_ball b (hFin b))).mono
            fun x hx ↦ mul_nonneg hx (hΔ0 x)) (hΔi.const_mul C)
        refine ae_of_all _ fun x ↦ ?_
        change brownianGreen3 V b x * (Δ v) x ≤ C * (Δ v) x
        by_cases hx : x ∈ ball b (3*r/32)
        · rw [hΔhole x hx, mul_zero, mul_zero]
        · apply mul_le_mul_of_nonneg_right _ (hΔ0 x)
          have hx' : 3*r/32 ≤ dist x b := le_of_not_gt (fun h ↦ hx (mem_ball.mpr h))
          refine (sub_le_self _ ENNReal.toReal_nonneg).trans ?_
          change newtonKernel3 b x ≤ C
          dsimp [C, newtonKernel3]
          have hxb : 0 < dist x b := (show 0 < 3*r/32 by positivity).trans_le hx'
          have hden : 0 < 4*Real.pi*dist x b := by positivity
          apply (div_le_div_iff₀ hden (show 0 < 3*Real.pi*r by positivity)).2
          nlinarith [mul_le_mul_of_nonneg_left hx' Real.pi_pos.le]
      _ = C * (∫ x in V, (Δ v) x) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (smoothed_laplacian_mass_bound (φ := φ) hCont hL (z := z) (R := 7*r/8) (by linarith)) hC.le
  have hConst : 13*C ≤ 16/r := by
    dsimp [C]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (show 0 < 3*Real.pi*r by positivity) hr).2
    nlinarith [mul_pos (show 0 < Real.pi-3 by linarith [Real.pi_gt_three]) hr]
  have hBig : v a ≤ (16/r) * μ.real (ball z r) := calc
    _ ≤ 13 * (∫ y, v y ∂harmonicMeasure V b) := hAmean.trans hCompare
    _ ≤ 13 * (C * μ.real (ball z r)) := mul_le_mul_of_nonneg_left hBmean (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hConst measureReal_nonneg
  rw [Real.dist_eq] at hsmall
  linarith only [(abs_le.mp hsmall).1, hBig]

end
end Harmonic
