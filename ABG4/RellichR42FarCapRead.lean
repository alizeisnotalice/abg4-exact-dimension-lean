module

public import ABG4.RellichR42FarCapRay
public import ABG4.RellichR42FarGraphMeasure

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient MeasureTheory RealInnerProductSpace Topology

noncomputable section

private theorem r42_far_affine_ray_height (c x n : Space) (hNorm : ‖n‖ = 1)
    (hPlane : inner ℝ (x-c) n = 0) (s : ℝ) :
    inner ℝ (x+s • n-c) n = s := by
  rw [add_sub_right_comm, inner_add_left, hPlane,zero_add,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hNorm,one_pow,mul_one]

theorem R42FarAtlas.patch_frontier {A E : Set Space} (P : R42FarAtlas A E) (hA : IsOpen A)
    {i : ℕ} {x : Space} (hx : x ∈ P.patch i) : x ∈ frontier A := by
  let n := affineFaceNormal (P.frame i)
  let B := ball (P.center i) (P.radius i)
  have hxBall : x ∈ B := ball_subset_ball (by linarith [P.pos_radius i]) (P.patch_geometry _ _ hx).1
  have hZero : inner ℝ (x-P.center i) n = 0 := (P.patch_geometry _ _ hx).2.2
  have hRay : Continuous (fun s : ℝ ↦ x+s • n) := by fun_prop
  have hRay' : Tendsto (fun s : ℝ ↦ x+s • n) (𝓝 (0:ℝ)) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using (hRay.continuousAt (x := (0:ℝ))).tendsto
  have hNear : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, x+s • n ∈ B :=
    (hRay'.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hxBall)
  have hPos : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, x+s • n ∈ A := by
    filter_upwards [hNear,(self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, 0 < s)] with s hs ht
    apply (P.chart_old i _ hs).2
    rwa [r42_far_affine_ray_height _ _ _ (norm_affineFaceNormal _) hZero]
  refine ⟨mem_closure_of_tendsto (hRay'.mono_left nhdsWithin_le_nhds) hPos,fun h ↦ ?_⟩
  exact hZero.not_gt ((P.chart_old i x hxBall).1 (hA.interior_eq ▸ h))

private theorem r42_far_ball_cart_square {y : Space} (hy : y ∈ ball r42FarCapCenter (1/128)) :
    (cartCoordinates y).1 ∈ rellichSquare (1/16) ∧ (cartCoordinates y).2 < 1/128 := by
  have hR : ‖y-r42FarCapCenter‖ ≤ 1/128 := (by
    simpa only [mem_ball,dist_eq_norm] using hy : ‖y-r42FarCapCenter‖ < 1/128).le
  have hp0 := (PiLp.norm_apply_le (y-r42FarCapCenter) 0).trans hR
  have hp1 := (PiLp.norm_apply_le (y-r42FarCapCenter) 1).trans hR
  have hp2 := (PiLp.norm_apply_le (y-r42FarCapCenter) 2).trans hR
  change ‖y 0-1/32‖ ≤ (1:ℝ)/128 at hp0
  change ‖y 1-1/32‖ ≤ (1:ℝ)/128 at hp1
  change ‖y 2- -(1/16:ℝ)‖ ≤ (1:ℝ)/128 at hp2
  rw [Real.norm_eq_abs,abs_le] at hp0 hp1 hp2
  change ((0 ≤ y 0 ∧ 0 ≤ y 1) ∧ (y 0 ≤ 1/16 ∧ y 1 ≤ 1/16)) ∧ y 2 < 1/128
  exact ⟨⟨⟨by linarith only [hp0.1],by linarith only [hp1.1]⟩,
    ⟨by linarith only [hp0.2],by linarith only [hp1.2]⟩⟩,by linarith only [hp2.2]⟩

private theorem r42_far_small_cap_frontier_graph {D : Set Space} (hD : IsOpen D)
    (P : CapProfile) {O : Set (Phase × ℝ)}
    (hWindow : rellichCartesianPoint ⁻¹' ball r42FarCapCenter (1/128) ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ D ↔ P.height (rellichHorizontalPoint w.1) < w.2)
    {y : Space} (hy : y ∈ ball r42FarCapCenter (1/128)) (hFront : y ∈ frontier D) :
    y ∈ Set.range (r42FarGraphPoint P) := by
  let W := ball r42FarCapCenter (1/128)
  let p := (cartCoordinates y).1
  have hAt (x : Space) (hx : x ∈ W) :
      x ∈ D ↔ P.height (rellichHorizontalPoint (cartCoordinates x).1) < (cartCoordinates x).2 := by
    have h := hGraph (cartCoordinates x) (hWindow (by simpa only [mem_preimage,rellichCartesianPoint_cartCoordinates]))
    rwa [rellichCartesianPoint_cartCoordinates] at h
  have hLow : (cartCoordinates y).2 ≤ P.height (rellichHorizontalPoint p) :=
    le_of_not_gt (fun h ↦ hFront.2 (hD.interior_eq.symm ▸ (hAt y hy).2 h))
  have hCl : y ∈ frontier (D ∩ W) ∩ W := by
    rw [frontier_inter_open_inter isOpen_ball]
    exact ⟨hFront,hy⟩
  have hClosed : IsClosed {x : Space | P.height (rellichHorizontalPoint (cartCoordinates x).1) ≤ (cartCoordinates x).2} :=
    isClosed_le (P.continuous_height.comp (rellichHorizontalPoint.continuous.comp
      (continuous_fst.comp cartCoordinates.continuous))) (continuous_snd.comp cartCoordinates.continuous)
  have hHigh := closure_minimal (s := D ∩ W)
    (fun x hx ↦ ((hAt x hx.2).1 hx.1).le) hClosed hCl.1.1
  have hEq : P.height (rellichHorizontalPoint p) = (cartCoordinates y).2 := le_antisymm hHigh hLow
  refine ⟨rellichHorizontalPoint p, ?_⟩
  change r42TracePoint (rellichHorizontalPoint p) (P.height (rellichHorizontalPoint p)) = y
  rw [r42TracePoint_cartesian, hEq]
  exact rellichCartesianPoint_cartCoordinates y

/-- Transport the actual old conormal on an affine atlas ray to the
one-sided gradient in the fixed local cap chart. -/
theorem r42_far_cap_conormal_square_le
    {A E : Set Space} (P : R42FarAtlas A E) (hA : IsOpen A)
    {U : Space → ℝ} (o : Space) {a : ℝ} (ha : 0 < a) (L : Space ≃ₗᵢ[ℝ] Space)
    (Q : CapProfile) {O : Set (Phase × ℝ)}
    (hO : IsOpen O)
    (data : SiteHarmonicData ((exitSimilarity o ha L) ⁻¹' A) (U ∘ exitSimilarity o ha L))
    (hCap : rellichGraphCap (Q.height ∘ rellichHorizontalPoint) (1/16) (1/128) ⊆ O)
    (hWindow : rellichCartesianPoint ⁻¹' ball r42FarCapCenter (1/128) ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ (exitSimilarity o ha L) ⁻¹' A ↔
      Q.height (rellichHorizontalPoint w.1) < w.2)
    {p : Phase}
    (hp : rellichCartesianPoint (p,Q.height (rellichHorizontalPoint p)) ∈ ball r42FarCapCenter (1/128))
    (hSeam : rellichCartesianPoint (p,Q.height (rellichHorizontalPoint p)) ∉ capProfileTrueGraphSeams Q)
    (hUnique : UniqueDiffWithinAt ℝ (rellichGraphCap (Q.height ∘ rellichHorizontalPoint) (1/16) (1/128))
      (p,Q.height (rellichHorizontalPoint p)))
    {i : ℕ} (hi : exitSimilarity o ha L (rellichCartesianPoint (p,Q.height (rellichHorizontalPoint p))) ∈ P.patch i)
    {q : ℝ} (hq : HasDerivWithinAt (fun s : ℝ ↦ U (exitSimilarity o ha L
      (rellichCartesianPoint (p,Q.height (rellichHorizontalPoint p))) + s • affineFaceNormal (P.frame i)))
        q (Ici 0) 0) :
    (a*q)^2 ≤ cartGradSqWithin (rellichGraphCap (Q.height ∘ rellichHorizontalPoint) (1/16) (1/128))
      (siteGraphCorrection (U ∘ exitSimilarity o ha L) (fun _ ↦ 0)) (p,Q.height (rellichHorizontalPoint p)) := by
  let H := Q.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap H (1/16) (1/128)
  let w := (p,H p)
  let y := rellichCartesianPoint w
  let F := exitSimilarity o ha L
  let n := affineFaceNormal (P.frame i)
  let n' := L.symm n
  have hn : ‖n‖ = 1 := norm_affineFaceNormal _
  have hw : w ∈ K := ⟨(r42_far_ball_cart_square hp).1,le_rfl,
    (Q.height_nonpos _).trans (by norm_num)⟩
  obtain ⟨g,hg,hAgree⟩ := exists_contDiffAt_siteCorrection_eqOn_cap data contDiff_const.contDiffAt hw
    ((show ∀ᶠ x in 𝓝 w, x ∈ O from hO.mem_nhds (hCap hw)).mono hGraph)
    (fun _ ↦ site_eventuallyEq_height_cartesian_affine Q p ((graph_point_off_capProfileTrueGraphSeams_iff Q p).mp hSeam))
  have hSmall : F y ∈ ball (P.center i) (P.radius i) :=
    ball_subset_ball (by linarith [P.pos_radius i]) (P.patch_geometry i _ hi).1
  have hZero : inner ℝ (F y-P.center i) n = 0 := (P.patch_geometry i _ hi).2.2
  have hMove (s : ℝ) : F (y+s • n') = F y+(a*s) • n := by
    simp only [F, exitSimilarity_apply, n', map_add, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_add, smul_smul, add_assoc]
  have hC : Continuous (fun s : ℝ ↦ y+s • n') := by fun_prop
  have hC₀ : Tendsto (fun s : ℝ ↦ y+s • n') (𝓝 (0:ℝ)) (𝓝 y) := by
    simpa only [zero_smul,add_zero] using (hC.continuousAt (x := (0:ℝ))).tendsto
  have hNear : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), y+s • n' ∈ ball r42FarCapCenter (1/128) :=
    hC₀.eventually (isOpen_ball.mem_nhds hp)
  have hFarNear : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), F (y+s • n') ∈ ball (P.center i) (P.radius i) :=
    (F.continuous.continuousAt.tendsto.comp hC₀).eventually (isOpen_ball.mem_nhds hSmall)
  have hRay : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, cartCoordinates (y+s • n') ∈ K := by
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,hFarNear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, 0 ≤ s)] with s hs hsF hs₀
    rcases hs₀.eq_or_lt with hs₀ | hs₀
    · simpa only [← hs₀,zero_smul,add_zero,y,cartCoordinates_rellichCartesianPoint] using hw
    · have hPos : inner ℝ (F (y+s • n')-P.center i) n = a*s := by
        rw [hMove, r42_far_affine_ray_height _ _ _ hn hZero]
      have hFluid := (P.chart_old i _ hsF).2 (by rw [hPos]; exact mul_pos ha hs₀)
      let wy := cartCoordinates (y+s • n')
      have hIn : wy ∈ O := hWindow (by simpa only [mem_preimage,wy,rellichCartesianPoint_cartCoordinates])
      have hSide := (hGraph wy hIn).1 (by
        change F (rellichCartesianPoint wy) ∈ A
        simpa only [wy,rellichCartesianPoint_cartCoordinates] using hFluid)
      exact ⟨(r42_far_ball_cart_square hs).1,hSide.le,(r42_far_ball_cart_square hs).2.le⟩
  have hUnit : ‖n'‖ = 1 := by dsimp [n']; rw [L.symm.norm_map,hn]
  exact r42_far_ray_square_le_trace hUnit hw hUnique hg hAgree hRay
    (r42_far_similarity_inward_derivative o ha L y n hq)


private theorem r42_far_horizontal_measurableEmbedding : MeasurableEmbedding rellichHorizontalPoint := by
  let e := ((@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv)
  have he : (e : Phase → Ambient 2) = rellichHorizontalPoint := by
    funext p
    rw [rellichHorizontalPoint_apply]
    rfl
  rw [← he]
  exact e.measurableEmbedding

/-- The estimate for the one-sided graph trace controls the actual atlas
conormal square on every small Hausdorff-area cap. -/
theorem r42_far_atlas_cap_square
    {A E : Set Space} (P : R42FarAtlas A E) {U f : Space → ℝ}
    (data : SiteHarmonicData A U) (hf : Measurable f)
    (hSlope : ∀ i x, x ∈ P.patch i →
      HasDerivWithinAt (fun s : ℝ ↦ U (x+s • affineFaceNormal (P.frame i))) (f x) (Ici 0) 0)
    (o : Space) (L : Space ≃ₗᵢ[ℝ] Space) (Q : CapProfile) {O : Set (Phase × ℝ)} {B : ℝ}
    (hLip : LipschitzWith 1 Q.height)
    (hMark : ∀ i, ‖(Q.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (hB : 0 ≤ B)
    (hV : ∀ x ∈ closedBall (exitSimilarity o (show 0 < (1/32:ℝ) by norm_num) L r42FarCapCenter) (1/512),
      U x ≤ B)
    (hO : IsOpen O)
    (hCap : rellichGraphCap (Q.height ∘ rellichHorizontalPoint) (1/16) (1/128) ⊆ O)
    (hWindow : rellichCartesianPoint ⁻¹' ball r42FarCapCenter (1/128) ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈
        (exitSimilarity o (show 0 < (1/32:ℝ) by norm_num) L) ⁻¹' A ↔
      Q.height (rellichHorizontalPoint w.1) < w.2) :
    let C := ball (exitSimilarity o (show 0 < (1/32:ℝ) by norm_num) L r42FarCapCenter) (1/4096)
    IntegrableOn (fun x ↦ (f x)^2) C P.area ∧
      (∫ x in C, (f x)^2 ∂P.area) ≤ 2^20*B^2 := by
  let a : ℝ := 1/32
  have ha : 0 < a := by norm_num [a]
  let F := exitSimilarity o ha L
  let z := F r42FarCapCenter
  let C := ball z (1/4096)
  let T := C ∩ P.region
  let Y := F ⁻¹' T
  let G := r42FarGraphPoint Q
  let S := G ⁻¹' Y
  let S' := rellichHorizontalPoint ⁻¹' S
  let H := Q.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap H (1/16) (1/128)
  let W := rellichTraceWindow H (1/16) r42FarCapMultiplier
  let v := U ∘ F
  let k (p : Phase) := cartGradSqWithin K (siteGraphCorrection v (fun _ ↦ 0)) (p,H p)
  let g (y : Space) := a*f (F y)
  let d (x : Ambient 2) := r42FarGraphJacobian Q x*(g (G x))^2
  let b (p : Phase) := rellichGraphJacobian H p*k p
  have hdat := r42_site_harmonic_data_comp_similarity data o ha L
  have hV' (y : Space) (hy : y ∈ closedBall r42FarCapCenter (1/16)) : v y ≤ B := by
    apply hV
    rw [mem_closedBall, r42_far_similarity_dist]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) ha.le).trans_eq (by norm_num [a])
  have hEnergy : IntegrableOn b W ∧ (∫ p in W, b p) ≤ 2^20*B^2 :=
    r42_far_cap_local_square Q hLip hMark graphMollifier tendsto_rOut_graphMollifier
      hdat hB hV' hO hCap hGraph
  have hY : MeasurableSet Y := F.continuous.measurable
    (isOpen_ball.measurableSet.inter P.measurable_region)
  have hSm : MeasurableSet S := r42_far_graph_point_measurable Q hY
  have hS'm : MeasurableSet S' := rellichHorizontalPoint.continuous.measurable hSm
  have hBsmall {y : Space} (hy : y ∈ Y) : y ∈ ball r42FarCapCenter (1/128) := by
    have h : F y ∈ C := hy.1
    rw [mem_ball, r42_far_similarity_dist] at h
    rw [mem_ball]
    linarith only [h]
  have hImage : G '' S = Y := by
    refine subset_antisymm (image_preimage_subset _ _) ?_
    intro y hy
    have hFront : y ∈ frontier (F ⁻¹' A) := by
      rw [← F.preimage_frontier]
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy.2
      exact P.patch_frontier data.isOpen hi
    obtain ⟨x,hx⟩ := r42_far_small_cap_frontier_graph hdat.isOpen Q hWindow hGraph (hBsmall hy) hFront
    refine ⟨x, ?_, hx⟩
    change r42FarGraphPoint Q x ∈ Y
    rw [hx]
    exact hy
  have hG (p : Phase) : G (rellichHorizontalPoint p) = rellichCartesianPoint (p,H p) :=
    r42TracePoint_cartesian _ _
  have hSW : S' ⊆ W := by
    intro p hp
    exact r42_far_cap_trace_window_contains (hG p ▸ hBsmall hp)
  have hD : ∀ᵐ p : Phase, DifferentiableAt ℝ Q.height (rellichHorizontalPoint p) :=
    measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving.tendsto_ae.eventually
      (capProfile_ae_differentiableAt Q)
  have hb0 : ∀ p, 0 ≤ b p := fun p ↦
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd (p : Phase) : 0 ≤ d (rellichHorizontalPoint p) :=
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hLe : ∀ᵐ p ∂volume.restrict S', d (rellichHorizontalPoint p) ≤ b p := by
    have hUni := ae_restrict_of_ae_restrict_of_subset hSW
      (ae_uniqueDiffWithinAt_capProfile_traceWindow Q hLip (by norm_num : (0:ℝ) < 1/128)
        r42FarCapMultiplier (L := 1/16))
    filter_upwards [ae_restrict_mem hS'm, ae_restrict_of_ae hD, hUni,
      ae_capProfile_graph_off_trueGraphSeams Q S'] with p hp hDiff hUnique hSeam
    have hpY : rellichCartesianPoint (p,H p) ∈ Y := hG p ▸ hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hpY.2
    have hPoint := r42_far_cap_conormal_square_le P data.isOpen o ha L Q hO hdat hCap hWindow
      hGraph (hBsmall hpY) hSeam hUnique hi (hSlope i _ hi)
    have hJ := r42_far_graphJacobian_cartesian Q p hDiff
    change r42FarGraphJacobian Q (rellichHorizontalPoint p) *
      (a*f (F (G (rellichHorizontalPoint p))))^2 ≤ b p
    rw [hJ,hG]
    exact mul_le_mul_of_nonneg_left hPoint (Real.sqrt_nonneg _)
  have hdMeas : Measurable (d ∘ rellichHorizontalPoint) :=
    ((measurable_r42FarGraphJacobian Q).mul
      ((((measurable_const.mul (hf.comp F.continuous.measurable))).comp
        (r42_far_graph_point_measurable Q)).pow_const 2)).comp rellichHorizontalPoint.continuous.measurable
  have hdInt : IntegrableOn (d ∘ rellichHorizontalPoint) S' :=
    (hEnergy.1.mono_set hSW).mono' hdMeas.aestronglyMeasurable
      (hLe.mono fun p hp ↦ by simpa only [comp_apply, Real.norm_eq_abs,abs_of_nonneg (hd p)] using hp)
  have hpre := measurePreserving_rellichHorizontalPoint.restrict_preimage_emb
    r42_far_horizontal_measurableEmbedding S
  have hdInt' : IntegrableOn d S := (hpre.integrable_comp_emb r42_far_horizontal_measurableEmbedding).1 hdInt
  have hdBound : (∫ x in S, d x) ≤ 2^20*B^2 := by
    rw [← measurePreserving_rellichHorizontalPoint.setIntegral_preimage_emb
      r42_far_horizontal_measurableEmbedding]
    exact (integral_mono_ae hdInt (hEnergy.1.mono_set hSW) hLe).trans
      ((setIntegral_mono_set hEnergy.1 (Eventually.of_forall hb0)
        (Eventually.of_forall (fun x (hx : x ∈ S') ↦ hSW hx))).trans hEnergy.2)
  have hArea := r42_far_capProfile_graph_integral (P := Q) hSm
    (f := fun y ↦ (g y)^2) ((measurable_const.mul (hf.comp F.continuous.measurable)).pow_const 2)
  change (IntegrableOn (fun y ↦ (g y)^2) (G '' S) μHE[2] ↔ IntegrableOn d S) ∧
    (∫ y in G '' S, (g y)^2 ∂μHE[2]) = ∫ x in S, d x at hArea
  rw [hImage] at hArea
  have hScale := r42_far_similarity_flux_square o ha L (S := T) hf
  change (IntegrableOn (fun y ↦ (g y)^2) Y μHE[2] ↔ IntegrableOn (fun x ↦ (f x)^2) T μHE[2]) ∧
    (∫ y in Y, (g y)^2 ∂μHE[2]) = ∫ x in T, (f x)^2 ∂μHE[2] at hScale
  change IntegrableOn (fun x ↦ (f x)^2) C P.area ∧
    (∫ x in C, (f x)^2 ∂P.area) ≤ 2^20*B^2
  have hRest : P.area.restrict C = (μHE[2] : Measure Space).restrict T := by
    rw [r42_far_atlas_area_eq_euclideanHausdorff,
      Measure.restrict_restrict isOpen_ball.measurableSet]
  refine ⟨?_, ?_⟩
  · change Integrable _ (P.area.restrict C)
    rw [hRest]
    exact hScale.1.mp (hArea.1.mpr hdInt')
  · rw [hRest, ← hScale.2, hArea.2]
    exact hdBound

#print axioms r42_far_atlas_cap_square
#print axioms r42_far_cap_conormal_square_le

end

end ABG4.Periodic
