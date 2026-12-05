module

public import ABG4.RellichSiteHarmonic
public import ABG4.RellichBrownianSeamTraceBound

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.Rellich
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

/-- The comparison minus the positive harmonic potential in site coordinates. -/
def siteGraphCorrection (U : Space → ℝ) (G : Phase × ℝ → ℝ) :
    Phase × ℝ → ℝ := fun w ↦ G w - U (rellichCartesianPoint w)

private theorem r42Site_cartesianPoint_cartCoordinates (x : Ambient 3) :
    rellichCartesianPoint (cartCoordinates x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem r42Site_cartesianPoint_contDiff : ContDiff ℝ ∞ rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ ∞
      (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

private theorem affineGraph_unitNormal (a p₁ p₂ : ℝ) (q : Phase) :
    let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
    ∃ (n : Ambient 3) (k : ℝ), ‖n‖ = 1 ∧ 0 < k ∧
      ∀ w : Phase × ℝ,
        plateHeight n (rellichCartesianPoint w - rellichCartesianPoint (q, A q)) =
          k * (w.2 - A w.1) := by
  let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
  let b : Ambient 3 := WithLp.toLp 2 ![-p₁, -p₂, 1]
  have hb : 0 < ‖b‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h2 := congrArg (fun x : Ambient 3 => x (2 : Fin 3)) he
    change (1 : ℝ) = 0 at h2
    norm_num at h2
  let k := ‖b‖⁻¹
  have hk : 0 < k := inv_pos.mpr hb
  refine ⟨k • b, k, ?_, hk, fun w => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact inv_mul_cancel₀ hb.ne'
  · rw [plateHeight_apply, real_inner_smul_right]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    change ((w.1.1 - q.1) * -p₁ + (w.1.2 - q.2) * -p₂ + (w.2 - A q) * 1) = w.2 - A w.1
    dsimp [A]
    ring

/-- The actual Brownian correction has a local ambient `C²` extension at a
point of the closed cap where the domain has the stated epigraph germ. At a
lower boundary point the height must also have an affine germ. -/
theorem exists_contDiffAt_siteCorrection_eqOn_cap {D : Set Space} {U : Space → ℝ}
    {L M : ℝ} {H : Phase → ℝ} {G : Phase × ℝ → ℝ} {w : Phase × ℝ}
    (data : SiteHarmonicData D U)
    (hG : ContDiffAt ℝ 2 G w) (hw : w ∈ rellichGraphCap H L M)
    (hGraph : ∀ᶠ x in 𝓝 w, rellichCartesianPoint x ∈ D ↔ H x.1 < x.2)
    (hFace : w.2 = H w.1 → ∃ a p₁ p₂ : ℝ,
      H =ᶠ[𝓝 w.1] fun p => a + p₁ * p.1 + p₂ * p.2) :
    ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧
      V =ᶠ[𝓝[rellichGraphCap H L M] w]
        fun x => G x - U (rellichCartesianPoint x) := by
  have hC : ContDiff ℝ 2 rellichCartesianPoint := r42Site_cartesianPoint_contDiff.of_le (by simp)
  rcases lt_or_eq_of_le hw.2.1 with hInt | hEq
  · have hwD := hGraph.self_of_nhds.mpr hInt
    have hU := (data.harmonic _ hwD).1
    exact ⟨fun x => G x - U (rellichCartesianPoint x),
      hG.sub (hU.comp w hC.contDiffAt), EventuallyEq.rfl⟩
  · obtain ⟨a, p₁, p₂, hAff⟩ := hFace hEq.symm
    let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
    let c := rellichCartesianPoint w
    have hAt : w.2 = A w.1 := hEq.symm.trans hAff.self_of_nhds
    have hc : c = rellichCartesianPoint (w.1, A w.1) :=
      congrArg rellichCartesianPoint (Prod.ext rfl hAt)
    have hAffNear : ∀ᶠ y in 𝓝 w, H y.1 = A y.1 :=
      (continuous_fst.tendsto w).eventually hAff
    have hGerm : ∀ᶠ y in 𝓝 w, rellichCartesianPoint y ∈ D ↔ A y.1 < y.2 := by
      filter_upwards [hGraph, hAffNear] with y hy he
      rw [← he, hy]
    have hCart : Tendsto cartCoordinates (𝓝 c) (𝓝 w) := by
      simpa only [c, cartCoordinates_rellichCartesianPoint] using
        cartCoordinates.continuous.tendsto c
    have hPhysGerm : ∀ᶠ x in 𝓝 c, x ∈ D ↔ A (cartCoordinates x).1 < (cartCoordinates x).2 := by
      filter_upwards [hCart.eventually hGerm] with x hx
      simpa only [r42Site_cartesianPoint_cartCoordinates] using hx
    obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hPhysGerm
    obtain ⟨n, k, hn, hk, hNorm⟩ := affineGraph_unitNormal a p₁ p₂ w.1
    have hNormal (y : Phase × ℝ) :
        plateHeight n (rellichCartesianPoint y - c) = k * (y.2 - A y.1) := by
      rw [hc]
      exact hNorm y
    have hHalf (x : Ambient 3) (hx : x ∈ ball c R) :
        x ∈ D ↔ 0 < plateHeight n (x - c) := by
      have hnormal := hNormal (cartCoordinates x)
      rw [r42Site_cartesianPoint_cartCoordinates] at hnormal
      have hdomain : x ∈ D ↔ A (cartCoordinates x).1 < (cartCoordinates x).2 := hBall hx
      rw [hdomain, hnormal, mul_pos_iff_of_pos_left hk, sub_pos]
    obtain ⟨W, hW, hWV⟩ :=
      exists_smooth_sitePotential_of_halfBall data hR hn hHalf
    have hNear : ∀ᶠ y in 𝓝 w, rellichCartesianPoint y ∈ ball c (R / 4) :=
      (hC.continuous.tendsto w).eventually
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    refine ⟨fun x => G x - W (rellichCartesianPoint x),
      hG.sub (((hW.of_le (by simp)).comp hC).contDiffAt), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds,
      hAffNear.filter_mono nhdsWithin_le_nhds] with y hy hnY hAY
    have hs : 0 ≤ plateHeight n (rellichCartesianPoint y - c) := by
      rw [hNormal, ← hAY]
      exact mul_nonneg hk.le (sub_nonneg.mpr hy.2.1)
    exact congrArg (G y - ·) (hWV ⟨ball_subset_closedBall hnY, hs⟩)

theorem r42Site_cartGradSq_eq_norm_gradient_at {v : Phase × ℝ → ℝ}
    (x : Space) (hv : DifferentiableAt ℝ v (cartCoordinates x)) :
    cartGradSq v (cartCoordinates x) = ‖∇ (v ∘ cartCoordinates) x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold cartGradSq
  apply Finset.sum_congr rfl
  intro i _
  have he : cartPartial v i (cartCoordinates x) =
      fderiv ℝ (v ∘ cartCoordinates) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [cartPartial, fderiv_comp x hv cartCoordinates.differentiableAt,
      ContinuousLinearMap.comp_apply, cartCoordinates.fderiv, cartCoordinates_basisFun]
  rw [he, EuclideanSpace.basisFun_apply, ← inner_gradient_left]
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]

private theorem cartGradSq_sub_le {G U : Phase × ℝ → ℝ} {w : Phase × ℝ}
    (hG : DifferentiableAt ℝ G w) (hU : DifferentiableAt ℝ U w) :
    cartGradSq (G - U) w ≤ 2 * cartGradSq G w + 2 * cartGradSq U w := by
  unfold cartGradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hd : cartPartial (G - U) i w = cartPartial G i w - cartPartial U i w := by
    simp [cartPartial, fderiv_sub hG hU]
  rw [hd]
  nlinarith [sq_nonneg (cartPartial G i w + cartPartial U i w)]

theorem tendsto_siteCorrection_collar_leakage
    {D : Set Space} {U : Space → ℝ} {L M : ℝ} {H : Phase → ℝ} (hH : Continuous H)
    (data : SiteHarmonicData D U)
    (hCap : cartCoordinates ⁻¹' rellichOpenCap H L M ⊆ D)
    {G : Phase × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hWi : IntegrableOn (cartGradSq (siteGraphCorrection U G)) (rellichGraphCap H L M))
    (hUi : IntegrableOn (fun x ↦ ‖∇ (U) x‖^2)
      (cartCoordinates ⁻¹' rellichOpenCap H L M))
    (T : ℕ → Set Space) (hT : ∀ j, MeasurableSet (T j))
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j)
    (hVol : Tendsto (fun j ↦ volume.real (rellichOpenCap H L M ∩
        rellichCartesianPoint ⁻¹' T j) / δ j) atTop (𝓝 0))
    (hBrownian : Tendsto (fun j ↦ (∫ x in cartCoordinates ⁻¹' rellichOpenCap H L M ∩ T j,
        ‖∇ (U) x‖^2) / δ j) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩ rellichCartesianPoint ⁻¹' T j,
      cartGradSq (siteGraphCorrection U G) w) / δ j) atTop (𝓝 0) := by
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let v := siteGraphCorrection U G
  let R (j : ℕ) := rellichCartesianPoint ⁻¹' T j
  let h (w : Phase × ℝ) := ‖∇ U (rellichCartesianPoint w)‖^2
  have hTO (j : ℕ) : MeasurableSet (R j) :=
    (hT j).preimage contDiff_rellichCartesianPoint.continuous.measurable
  have hOp := (isOpen_rellichOpenCap hH L M).measurableSet
  have hC := isCompact_rellichGraphCap hH L M
  have hG2 : ContDiff ℝ (1+1) G := hG.of_le (by norm_num)
  have hQ : Continuous (cartGradSq G) := (cartGradSq_contDiff hG2).continuous
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn hQ.continuousOn
  have hcEq (j : ℕ) : volume.restrict (cap ∩ R j) = volume.restrict (op ∩ R j) := by
    rw [inter_comm cap, inter_comm op, ← Measure.restrict_restrict (hTO j),
      ← Measure.restrict_restrict (hTO j), restrict_rellichGraphCap_eq_open hH L M]
  have hEq : (U ∘ rellichCartesianPoint) ∘ cartCoordinates = U := by
    funext x
    simp only [comp_apply,rellichCartesianPoint_cartCoordinates]
  have hPoint (w : Phase × ℝ) (hw : w ∈ op) : cartGradSq v w ≤ 2*A+2*h w := by
    let x := rellichCartesianPoint w
    have hx : cartCoordinates x = w := cartCoordinates_rellichCartesianPoint w
    have hxD : x ∈ D := hCap (by change cartCoordinates x ∈ op; rwa [hx])
    have hUd : DifferentiableAt ℝ U x :=
      (data.harmonic x hxD).1.differentiableAt
        (by norm_num)
    have hUD : DifferentiableAt ℝ (U ∘ rellichCartesianPoint) w :=
      hUd.comp w ((contDiff_rellichCartesianPoint.differentiable (by simp)) w)
    have hc := cartGradSq_sub_le (hG.differentiable (by norm_num) w) hUD
    have hq : cartGradSq (U ∘ rellichCartesianPoint) w = h w := by
      have he := r42Site_cartGradSq_eq_norm_gradient_at (v := U ∘ rellichCartesianPoint) x (hx.symm ▸ hUD)
      simpa only [hx,hEq,h,x] using he
    change cartGradSq v w ≤ _ at hc
    rw [hq] at hc
    have hGbd := (le_abs_self (cartGradSq G w)).trans
      (by simpa only [Real.norm_eq_abs] using hA w (rellichOpenCap_subset H L M hw))
    linarith
  let e := rellichCartesianChart
  have he : MeasurableEmbedding cartCoordinates := e.measurableEmbedding
  have hPre (j : ℕ) : cartCoordinates ⁻¹' (op ∩ R j) =
      cartCoordinates ⁻¹' op ∩ T j := by
    ext x
    change (_ ∧ rellichCartesianPoint (cartCoordinates x) ∈ T j) ↔ _
    rw [rellichCartesianPoint_cartCoordinates]
    rfl
  have hVar (j : ℕ) : (∫ w in op ∩ R j, h w) =
      ∫ x in cartCoordinates ⁻¹' op ∩ T j, ‖∇ U x‖^2 := by
    rw [← measurePreserving_cartCoordinates.setIntegral_preimage_emb he h _, hPre]
    simp only [h,rellichCartesianPoint_cartCoordinates]
  have hUi' (j : ℕ) : IntegrableOn h (op ∩ R j) := by
    change Integrable h (volume.restrict (op ∩ R j))
    rw [← (measurePreserving_cartCoordinates.restrict_preimage_emb he (op ∩ R j)).integrable_comp_emb he,
      hPre]
    have hfun : h ∘ cartCoordinates = fun x ↦ ‖∇ U x‖^2 := by
      funext x
      change ‖∇ U (rellichCartesianPoint (cartCoordinates x))‖^2 = _
      rw [rellichCartesianPoint_cartCoordinates]
    rw [hfun]
    exact hUi.mono_set inter_subset_left
  have hBound (j : ℕ) : (∫ w in cap ∩ R j, cartGradSq v w) / δ j ≤
      2*A*(volume.real (op ∩ R j) / δ j) +
        2*((∫ x in cartCoordinates ⁻¹' op ∩ T j, ‖∇ U x‖^2) / δ j) := by
    have hwi : IntegrableOn (cartGradSq v) (op ∩ R j) :=
      hWi.mono_set (fun _ hw ↦ rellichOpenCap_subset H L M hw.1)
    have hci : IntegrableOn (fun _ : Phase × ℝ ↦ 2*A) (op ∩ R j) :=
      (continuous_const.continuousOn.integrableOn_compact hC).mono_set
        (fun _ hw ↦ rellichOpenCap_subset H L M hw.1)
    have hB := setIntegral_mono_on hwi (hci.add ((hUi' j).const_mul 2))
      (hOp.inter (hTO j)) (fun w hw ↦ hPoint w hw.1)
    change (∫ x in op ∩ R j, cartGradSq v x) ≤ ∫ x in op ∩ R j, 2 * A + 2 * h x at hB
    rw [integral_add hci ((hUi' j).const_mul 2), setIntegral_const, smul_eq_mul,
      integral_const_mul, hVar j] at hB
    change (∫ w, cartGradSq v w ∂volume.restrict (cap ∩ R j)) / δ j ≤ _
    rw [hcEq j]
    refine (div_le_div_of_nonneg_right hB (hδ j).le).trans_eq ?_
    ring
  have hLowerE (j : ℕ) : 0 ≤ (∫ w in cap ∩ R j, cartGradSq v w) / δ j :=
    div_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hδ j).le
  exact squeeze_zero hLowerE hBound
    (by simpa only [mul_zero, add_zero] using (hVol.const_mul (2*A)).add (hBrownian.const_mul 2))

theorem integrableOn_siteCorrection_and_potential_energy
    {D : Set Space} {U : Space → ℝ} {L M : ℝ} {H : Phase → ℝ} (hH : Continuous H)
    (data : SiteHarmonicData D U)
    (hCap : cartCoordinates ⁻¹' rellichOpenCap H L M ⊆ D)
    {G : Phase × ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    IntegrableOn (cartGradSq (siteGraphCorrection U G)) (rellichGraphCap H L M) ∧
    IntegrableOn (fun x ↦ ‖∇ (U) x‖^2)
      (cartCoordinates ⁻¹' rellichOpenCap H L M) := by
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let V := U ∘ rellichCartesianPoint
  let v := siteGraphCorrection U G
  have hC := isCompact_rellichGraphCap hH L M
  have hK : IsCompact (cartCoordinates ⁻¹' cap) := rellichCartesianChart.isCompact_preimage.mpr hC
  obtain ⟨T,hT⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max 1 (T+1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hsub : cartCoordinates ⁻¹' op ⊆ D ∩ ball 0 R := by
    intro x hx
    refine ⟨hCap hx, ?_⟩
    rw [mem_ball,dist_zero_right]
    have hxc : x ∈ cartCoordinates ⁻¹' cap := rellichOpenCap_subset H L M hx
    exact ((hT x hxc).trans_lt (by linarith : T < T+1)).trans_le (le_max_right _ _)
  let b : ContDiffBump (0 : Space) := ⟨R, R+1, hR, by linarith⟩
  have hInt := (caccioppoli_up_to_boundary data.isOpen data.harmonic data.continuous
    data.positive data.zero b.contDiff b.hasCompactSupport b.nonneg').1
  have hULocal : IntegrableOn (fun x ↦ ‖∇ U x‖^2) (D ∩ ball 0 R) := by
    refine (hInt.mono_set inter_subset_left).congr_fun ?_
      (data.isOpen.inter isOpen_ball).measurableSet
    intro x hx
    change (b x)^2 * ‖∇ U x‖^2 = ‖∇ U x‖^2
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_pow, one_mul]
  have hUi : IntegrableOn (fun x ↦ ‖∇ U x‖^2) (cartCoordinates ⁻¹' op) :=
    hULocal.mono_set hsub
  have hQo : IntegrableOn (fun w ↦ ‖∇ U (rellichCartesianPoint w)‖^2) op := by
    let e := rellichCartesianChart
    have he : MeasurableEmbedding cartCoordinates := e.measurableEmbedding
    change Integrable (fun w ↦ ‖∇ U (rellichCartesianPoint w)‖^2) (volume.restrict op)
    rw [← (measurePreserving_cartCoordinates.restrict_preimage_emb he op).integrable_comp_emb he]
    change Integrable (fun x ↦ ‖∇ U (rellichCartesianPoint (cartCoordinates x))‖^2) _
    rw [show (fun x ↦ ‖∇ U (rellichCartesianPoint (cartCoordinates x))‖^2) =
      (fun x ↦ ‖∇ U x‖^2) from funext fun x ↦ by rw [rellichCartesianPoint_cartCoordinates]]
    exact hUi
  have hG2 : ContDiff ℝ (1+1) G := hG.of_le (by norm_num)
  have hGi : IntegrableOn (cartGradSq G) op :=
    (cartGradSq_contDiff hG2).continuous.continuousOn.integrableOn_compact hC |>.mono_set
      (rellichOpenCap_subset H L M)
  have hVm : Measurable (cartGradSq v) := Finset.univ.measurable_fun_sum fun i _ ↦
    (measurable_fderiv_apply_const ℝ v (cartAxis i)).pow_const 2
  have hEq : V ∘ cartCoordinates = U := by
    funext x
    simp only [V,comp_apply,rellichCartesianPoint_cartCoordinates]
  have hPoint (w : Phase × ℝ) (hw : w ∈ op) :
      cartGradSq v w ≤ 2*cartGradSq G w + 2*‖∇ U (rellichCartesianPoint w)‖^2 := by
    let x := rellichCartesianPoint w
    have hx : cartCoordinates x = w := cartCoordinates_rellichCartesianPoint w
    have hxD : x ∈ D := hCap (by change cartCoordinates x ∈ op; rwa [hx])
    have hUd : DifferentiableAt ℝ U x :=
      (data.harmonic x hxD).1.differentiableAt
        (by norm_num)
    have hV : DifferentiableAt ℝ V w :=
      hUd.comp w ((contDiff_rellichCartesianPoint.differentiable (by simp)) w)
    have hB := cartGradSq_sub_le (hG.differentiable (by norm_num) w) hV
    have he := r42Site_cartGradSq_eq_norm_gradient_at (v := V) x (hx.symm ▸ hV)
    rw [hx,hEq] at he
    change cartGradSq v w ≤ _ at hB
    rwa [he] at hB
  refine ⟨?_,hUi⟩
  change Integrable (cartGradSq v) (volume.restrict cap)
  rw [restrict_rellichGraphCap_eq_open hH L M]
  exact ((hGi.const_mul 2).add (hQo.const_mul 2)).mono_nonneg hVm.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ((ae_restrict_mem (isOpen_rellichOpenCap hH L M).measurableSet).mono hPoint)
theorem cartLaplacian_siteGraphCorrection_eq_on_domain
    {D : Set Space} {U : Space → ℝ} {G : Phase × ℝ → ℝ}
    (data : SiteHarmonicData D U) (hG : ContDiff ℝ 2 G)
    {w : Phase × ℝ} (hw : rellichCartesianPoint w ∈ D) :
    cartLaplacian (siteGraphCorrection U G) w = cartLaplacian G w := by
  let x := rellichCartesianPoint w
  let v := siteGraphCorrection U G
  have hx : cartCoordinates x = w := cartCoordinates_rellichCartesianPoint w
  have hU := (data.harmonic x hw).1
  have hUc : ContDiffAt ℝ 2 (U ∘ rellichCartesianPoint) w :=
    hU.comp w (r42Site_cartesianPoint_contDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hv : ContDiffAt ℝ 2 v w := by
    change ContDiffAt ℝ 2 (G - (U ∘ rellichCartesianPoint)) w
    exact hG.contDiffAt.sub hUc
  have hFull : v ∘ cartCoordinates = (G ∘ cartCoordinates) - U := by
    funext y
    simp only [Function.comp_apply, v, siteGraphCorrection, Pi.sub_apply,
      r42Site_cartesianPoint_cartCoordinates]
  have hLapU : Δ U x = 0 :=
    (data.harmonic x hw).2.self_of_nhds
  have hGc : ContDiffAt ℝ 2 (G ∘ cartCoordinates) x :=
    (hG.comp cartCoordinates.contDiff).contDiffAt
  rw [← hx, cartLaplacian_eq_laplacian_of_contDiffAt x (hx.symm ▸ hv),
    cartLaplacian_eq_laplacian hG x, hFull, hGc.laplacian_sub hU, hLapU, sub_zero]

/-- On any subset of the closed graph cap, in particular the closed or the active
cap, the forcing agrees almost everywhere with that of the smooth profile.
Both the forcing and its square are integrable there. -/
theorem siteGraphCorrection_forcing_on_cap_subset
    {D : Set Space} {U : Space → ℝ} {L M : ℝ} {H : Phase → ℝ} {G : Phase × ℝ → ℝ}
    {K : Set (Phase × ℝ)} (hH : Continuous H) (data : SiteHarmonicData D U)
    (hCap : ∀ w ∈ rellichOpenCap H L M, rellichCartesianPoint w ∈ D)
    (hG : ContDiff ℝ 2 G) (hK : K ⊆ rellichGraphCap H L M) :
    (cartLaplacian (siteGraphCorrection U G) =ᵐ[volume.restrict K] cartLaplacian G) ∧
    IntegrableOn (cartLaplacian (siteGraphCorrection U G)) K ∧
    IntegrableOn (fun w => (cartLaplacian (siteGraphCorrection U G) w)^2) K ∧
    (∫ w in K, (cartLaplacian (siteGraphCorrection U G) w)^2) =
      ∫ w in K, (cartLaplacian G w)^2 := by
  have hEqCap : cartLaplacian (siteGraphCorrection U G) =ᵐ[
      volume.restrict (rellichGraphCap H L M)] cartLaplacian G := by
    rw [restrict_rellichGraphCap_eq_open hH L M]
    exact (ae_restrict_mem (isOpen_rellichOpenCap hH L M).measurableSet).mono fun w hw =>
      cartLaplacian_siteGraphCorrection_eq_on_domain data hG (hCap w hw)
  have hEq : cartLaplacian (siteGraphCorrection U G) =ᵐ[volume.restrict K] cartLaplacian G :=
    ae_mono (Measure.restrict_mono_set volume hK) hEqCap
  have hEqSq : (fun w => (cartLaplacian (siteGraphCorrection U G) w)^2) =ᵐ[volume.restrict K]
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

theorem tendsto_sitePotential_collar_gradient_of_value
    {D K S : Set Space} {U : Space → ℝ} (data : SiteHarmonicData D U)
    (hK : MeasurableSet K) (hKD : K ⊆ D)
    {ζ : Space → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζb : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) (hζK : ∀ x ∈ K, ζ x = 1)
    {C : ℝ} (hC : 0 ≤ C) (hζgrad : ∀ x, ‖∇ ζ x‖ ≤ C)
    {δ : ℕ → ℝ} (hδpos : ∀ j, 0 < δ j) (hδbd : ∀ j, δ j ≤ 1)
    (hValue : Tendsto (fun j ↦ (∫ x in tsupport ζ ∩ {x | infDist x S ≤ 16*δ j}, U x^2) /
        (δ j)^3) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (∫ x in K ∩ {x | infDist x S ≤ 4*δ j}, ‖∇ U x‖ ^ 2) /
      δ j) atTop (𝓝 0) := by
  let A (j : ℕ) := K ∩ {x | infDist x S ≤ 4*δ j}
  let T (j : ℕ) := tsupport ζ ∩ {x | infDist x S ≤ 16*δ j}
  have htm (j : ℕ) : IsClosed {x : Space | infDist x S ≤ 16*δ j} :=
    isClosed_le (lipschitz_infDist_pt S).continuous continuous_const
  have hTc (j : ℕ) : IsCompact (T j) := hζc.inter_right (htm j)
  have hAm (j : ℕ) : MeasurableSet (A j) := hK.inter
    (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const).measurableSet
  have hx (j : ℕ) :=
    exists_caccioppoli_collar_test S K hζ hζc hζb hζK hC hζgrad (hδpos j) (hδbd j)
  obtain ⟨η,hη,hηc,hη₀,hηA,hηT,hgrad⟩ : ∃ (η : ℕ → Space → ℝ),
      (∀ j, ContDiff ℝ 1 (η j)) ∧ (∀ j, HasCompactSupport (η j)) ∧
      (∀ j x, 0 ≤ η j x) ∧ (∀ j, ∀ x ∈ A j, η j x = 1) ∧
      (∀ j, ∀ x ∉ T j, ∇ (η j) x = 0) ∧ (∀ j x, ‖∇ (η j) x‖ ≤ (C+1) / δ j) := by
    choose η hη hηc hη₀ hηA hηT hgrad using hx
    exact ⟨η,hη,hηc,hη₀,hηA,hηT,hgrad⟩
  have huc := data.continuous
  exact tendsto_collar_gradient_leakage_of_value data.isOpen
    data.harmonic huc data.positive data.zero
    A T η δ hδpos hη hηc hη₀ hAm (fun _ _ hx ↦ hKD hx.1)
    (fun j ↦ (hTc j).measurableSet) hηA hηT
    (fun j ↦ (huc.pow 2).continuousOn.integrableOn_compact (hTc j))
    (by positivity) (fun j x _ ↦ hgrad j x) hValue

theorem site_eventuallyEq_height_cartesian_affine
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
theorem capProfile_siteCorrection_R42_trace_bound_of_collar_leakage
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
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
    (hWi : IntegrableOn (cartGradSq (siteGraphCorrection U G))
      (rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M))
    (hFi : IntegrableOn (fun w ↦ (cartLaplacian (siteGraphCorrection U G) w)^2)
      (rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ))
    (hWb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq (siteGraphCorrection U G) w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian (siteGraphCorrection U G) w)^2) ≤ F^2)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hLeak : (capProfileTrueGraphSeams P).Nonempty →
      let H := P.height ∘ rellichHorizontalPoint
      Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
        {w | Metric.infDist (rellichCartesianPoint w) (capProfileTrueGraphSeams P) ≤ 4 * δ j},
          cartGradSq (siteGraphCorrection U G) w) / δ j) atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    let A := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M)
      (siteGraphCorrection U G) (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) A ∧
      (∫ p in A, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in A, q p) ≤ R := by
  let H := P.height ∘ rellichHorizontalPoint
  let cap := rellichGraphCap H L M
  have hTop (p : Phase) : H p ≤ M := (P.height_nonpos _).trans hM.le
  have hBdry : EqOn (rellichGraphTrace H (siteGraphCorrection U G))
      (rellichGraphTrace H G) (rellichSquare L) := by
    intro p hp
    have hc : (p,H p) ∈ cap := ⟨hp,le_rfl,hTop p⟩
    have hOutside : rellichCartesianPoint (p,H p) ∉ D :=
      fun h ↦ lt_irrefl (H p) ((hGraph _ (hCap hc)).mp h)
    simp only [rellichGraphTrace,siteGraphCorrection, data.zero _ hOutside, sub_zero]
  have hLoc (w : Phase × ℝ) (hw : w ∈ cap)
      (hOff : rellichCartesianPoint w ∉ capProfileTrueGraphSeams P) :
      ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧
        V =ᶠ[𝓝[cap] w] siteGraphCorrection U G := by
    have hNear : ∀ᶠ x in 𝓝 w, x ∈ O := hO.mem_nhds (hCap hw)
    exact exists_contDiffAt_siteCorrection_eqOn_cap data hG.contDiffAt hw
      (hNear.mono hGraph) fun hz ↦ site_eventuallyEq_height_cartesian_affine P w.1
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

#print axioms capProfile_siteCorrection_R42_trace_bound_of_collar_leakage
#print axioms tendsto_sitePotential_collar_gradient_of_value

end
end ABG4.Periodic
