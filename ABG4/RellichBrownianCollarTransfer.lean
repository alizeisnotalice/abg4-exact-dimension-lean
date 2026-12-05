module

public import ABG4.RellichBrownianTraceBound
public import ABG4.RellichWeakEnergy

/-!
# Transporting Brownian collar energy to the fixed Cartesian cap
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Metric Set Harmonic
open scoped ContDiff Gradient Topology

noncomputable section

private theorem cartGradSq_eq_norm_gradient_at {v : Phase × ℝ → ℝ}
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

/-- Volume-preserving Cartesian coordinates and the bounded gradient of
the smooth comparison profile transfer physical Brownian collar leakage
to the exact correction used in the fixed-cap R42 estimate. -/
theorem tendsto_brownianCorrection_collar_leakage
    {D : Set (Ambient 3)} {B L M : ℝ} {H : Phase → ℝ} (hH : Continuous H)
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hCap : cartCoordinates ⁻¹' rellichOpenCap H L M ⊆ D)
    {G : Phase × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hWi : IntegrableOn (cartGradSq (brownianGraphCorrection D G)) (rellichGraphCap H L M))
    (hUi : IntegrableOn (fun x ↦ ‖∇ (planarFluxPotential (n := 2) D) x‖^2)
      (cartCoordinates ⁻¹' rellichOpenCap H L M))
    (T : ℕ → Set Space) (hT : ∀ j, MeasurableSet (T j))
    {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j)
    (hVol : Tendsto (fun j ↦ volume.real (rellichOpenCap H L M ∩
        rellichCartesianPoint ⁻¹' T j) / δ j) atTop (𝓝 0))
    (hBrownian : Tendsto (fun j ↦ (∫ x in cartCoordinates ⁻¹' rellichOpenCap H L M ∩ T j,
        ‖∇ (planarFluxPotential (n := 2) D) x‖^2) / δ j) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩ rellichCartesianPoint ⁻¹' T j,
      cartGradSq (brownianGraphCorrection D G) w) / δ j) atTop (𝓝 0) := by
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let v := brownianGraphCorrection D G
  let U := planarFluxPotential (n := 2) D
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
      ((harmonicOnNhd_planarFluxPotential hD hUpper hLower) x hxD).1.differentiableAt
        (by norm_num)
    have hUD : DifferentiableAt ℝ (U ∘ rellichCartesianPoint) w :=
      hUd.comp w ((contDiff_rellichCartesianPoint.differentiable (by simp)) w)
    have hc := cartGradSq_sub_le (hG.differentiable (by norm_num) w) hUD
    have hq : cartGradSq (U ∘ rellichCartesianPoint) w = h w := by
      have he := cartGradSq_eq_norm_gradient_at (v := U ∘ rellichCartesianPoint) x (hx.symm ▸ hUD)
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

/-- Boundary Caccioppoli supplies the local integrability of the actual
Brownian and correction gradient energies on the cap. -/
theorem integrableOn_brownianCorrection_and_potential_energy
    {D : Set (Ambient 3)} {B L M : ℝ} {H : Phase → ℝ} (hH : Continuous H)
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3,
        dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ)
    (hCap : cartCoordinates ⁻¹' rellichOpenCap H L M ⊆ D)
    {G : Phase × ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    IntegrableOn (cartGradSq (brownianGraphCorrection D G)) (rellichGraphCap H L M) ∧
    IntegrableOn (fun x ↦ ‖∇ (planarFluxPotential (n := 2) D) x‖^2)
      (cartCoordinates ⁻¹' rellichOpenCap H L M) := by
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let U := planarFluxPotential (n := 2) D
  let V := U ∘ rellichCartesianPoint
  let v := brownianGraphCorrection D G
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
  have hMem := (ABG4.Rellich.planarFluxPotential_h1_on_ball_cap
    hD hConnected hUpper hLower hExterior 0 hR).2.1
  have hULocal : IntegrableOn (fun x ↦ ‖∇ U x‖^2) (D ∩ ball 0 R) :=
    hMem.norm.integrable_sq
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
      ((harmonicOnNhd_planarFluxPotential hD hUpper hLower) x hxD).1.differentiableAt
        (by norm_num)
    have hV : DifferentiableAt ℝ V w :=
      hUd.comp w ((contDiff_rellichCartesianPoint.differentiable (by simp)) w)
    have hB := cartGradSq_sub_le (hG.differentiable (by norm_num) w) hV
    have he := cartGradSq_eq_norm_gradient_at (v := V) x (hx.symm ▸ hV)
    rw [hx,hEq] at he
    change cartGradSq v w ≤ _ at hB
    rwa [he] at hB
  refine ⟨?_,hUi⟩
  change Integrable (cartGradSq v) (volume.restrict cap)
  rw [restrict_rellichGraphCap_eq_open hH L M]
  exact ((hGi.const_mul 2).add (hQo.const_mul 2)).mono_nonneg hVm.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ((ae_restrict_mem (isOpen_rellichOpenCap hH L M).measurableSet).mono hPoint)

#print axioms tendsto_brownianCorrection_collar_leakage
#print axioms integrableOn_brownianCorrection_and_potential_energy

end
end ABG4.Periodic
