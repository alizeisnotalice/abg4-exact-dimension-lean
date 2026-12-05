module

public import ABG4.RellichR42FaceNormalization
public import ABG4.RellichR42ModelGradient
public import ABG4.BrownianAffineReflection

@[expose] public section

namespace ABG4.Periodic

open ABG4.ReflectedKernel ABG4.Rellich
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

/-- At a flat zero face, the nonnegative inward derivative of a smooth
continuation is the Euclidean gradient norm. -/
theorem r42_fderiv_norm_eq_inward_of_flat_zero
    {g : Space → ℝ} {c n : Space} (hn : ‖n‖ = 1)
    (hg : DifferentiableAt ℝ g c)
    (hZero : ∀ᶠ y in 𝓝[{y | ⟪y-c,n⟫_ℝ = 0}] c, g y = 0)
    (hPos : 0 ≤ fderiv ℝ g c n) :
    ‖fderiv ℝ g c‖ = fderiv ℝ g c n := by
  let A := fderiv ℝ g c
  have hTang (v : Space) (hv : ⟪v,n⟫_ℝ = 0) : A v = 0 := by
    let l := fun s : ℝ ↦ c + s • v
    have hLine : HasDerivAt l v 0 := by
      simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
    have hL0 : l 0 = c := by simp [l]
    have hL (s : ℝ) : l s ∈ {y | ⟪y-c,n⟫_ℝ = 0} := by
      change ⟪c+s • v-c,n⟫_ℝ = 0
      rw [add_comm c, add_sub_cancel_right, real_inner_smul_left, hv, mul_zero]
    have hl : Tendsto l (𝓝 0) (𝓝[{y | ⟪y-c,n⟫_ℝ = 0}] c) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hL0 ▸ hLine.continuousAt, Eventually.of_forall hL⟩
    have hDer : HasDerivAt (g ∘ l) (A v) 0 := by
      exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hL0.symm
    have hEq : g ∘ l =ᶠ[𝓝 0] (fun _ : ℝ ↦ 0) := hl.eventually hZero
    rw [← hDer.deriv, hEq.deriv_eq, deriv_const]
  have hRep (v : Space) : A v = ⟪v,n⟫_ℝ * A n := by
    have hv : ⟪v - ⟪v,n⟫_ℝ • n,n⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      ring
    exact sub_eq_zero.mp (by simpa only [map_sub, map_smul, smul_eq_mul] using hTang _ hv)
  refine le_antisymm (A.opNorm_le_bound hPos ?_) ?_
  · intro v
    rw [Real.norm_eq_abs, hRep, abs_mul, abs_of_nonneg hPos]
    have h := abs_real_inner_le_norm v n
    rw [hn, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h hPos).trans_eq (mul_comm _ _)
  · have hA : 0 ≤ A n := hPos
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA, hn, mul_one] using A.le_opNorm n

private def r42CartesianCLM : (Phase × ℝ) →L[ℝ] Space :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin 3 ↦
      ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ),
        ContinuousLinearMap.snd ℝ Phase ℝ] i))

private theorem r42CartesianCLM_eq (w : Phase × ℝ) :
    r42CartesianCLM w = rellichCartesianPoint w := by
  ext i
  fin_cases i <;> rfl

private theorem r42CartesianCLM_axis (i : Fin 3) :
    r42CartesianCLM (cartAxis i) = EuclideanSpace.single i 1 := by
  rw [r42CartesianCLM_eq]
  fin_cases i <;> ext k <;> fin_cases k <;> rfl

/-- The one-sided derivative of an actual potential on the cap is the
normal derivative of any smooth local extension through a regular face. -/
theorem r42_oneSided_flux_eq_of_flat_extension
    {U g : Space → ℝ} {K : Set (Phase × ℝ)} {w : Phase × ℝ} {n : Space}
    (hw : w ∈ K) (hK : UniqueDiffWithinAt ℝ K w) (hn : ‖n‖ = 1)
    (hg : DifferentiableAt ℝ g (rellichCartesianPoint w))
    (hAgree : U ∘ rellichCartesianPoint =ᶠ[𝓝[K] w] g ∘ rellichCartesianPoint)
    (hZero : let c := rellichCartesianPoint w
      ∀ᶠ y in 𝓝[{y | ⟪y-c,n⟫_ℝ = 0}] c, g y = 0)
    (hPos : 0 ≤ fderiv ℝ g (rellichCartesianPoint w) n) :
    ‖cartDerivativeVector (fderivWithin ℝ (U ∘ rellichCartesianPoint) K w)‖ =
      fderiv ℝ g (rellichCartesianPoint w) n := by
  have hG : HasFDerivAt (g ∘ rellichCartesianPoint)
      ((fderiv ℝ g (rellichCartesianPoint w)).comp r42CartesianCLM) w := by
    have hC : HasFDerivAt rellichCartesianPoint r42CartesianCLM w := by
      rw [← show (r42CartesianCLM : Phase × ℝ → Space) = rellichCartesianPoint from
        funext r42CartesianCLM_eq]
      exact r42CartesianCLM.hasFDerivAt
    exact hg.hasFDerivAt.comp w hC
  rw [hAgree.fderivWithin_eq_of_mem hw, fderivWithin_eq_fderiv hK hG.differentiableAt, hG.fderiv]
  let c := rellichCartesianPoint w
  have hVec : cartDerivativeVector ((fderiv ℝ g c).comp r42CartesianCLM) = gradient g c := by
    ext i
    change fderiv ℝ g c (r42CartesianCLM (cartAxis i)) = gradient g c i
    rw [r42CartesianCLM_axis]
    symm
    simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] using
      (inner_gradient_left (f := g) (x := c) (y := EuclideanSpace.single i 1))
  rw [hVec, show ‖gradient g c‖ = ‖fderiv ℝ g c‖ from by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]]
  exact r42_fderiv_norm_eq_inward_of_flat_zero hn hg hZero hPos

private theorem r42_siteDilation_planeHeight (o c y n : Space) (t : ℝ) :
    ⟪r42SiteDilation o t y - r42SiteDilation o t c,n⟫_ℝ = t * ⟪y-c,n⟫_ℝ := by
  rw [r42SiteDilation, r42SiteDilation, add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_left]

/-- The exact physical post-site entrance law and the normalized one-sided
gradient agree on a true affine face. One only needs the local affine
positive-side germ and the one-sided cap tangent condition. -/
theorem r42_actual_face_entrance_and_trace
    {E : Set Space} (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    {H : ℝ} (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (o c n : Space) {t lam R : ℝ} (ht : 0 < t) (hlam : 0 < lam) (hR : 0 < R)
    (hn : ‖n‖ = 1)
    (hHalf : ∀ z ∈ ball (r42SiteDilation o t c) R, z ∈ E ↔
      0 < ⟪z - r42SiteDilation o t c,n⟫_ℝ) :
    let V := ball (r42SiteDilation o t c) (R/4)
    let V₀ := r42SiteDilation o t ⁻¹' V
    ∃ (L : Space ≃ₗᵢ[ℝ] Space) (G : Space → ℝ),
      affineFaceNormal L = n ∧ ContDiff ℝ 2 G ∧
      ((affineFaceDerivativeMeasure c L G).restrict V₀).map (r42SiteDilation o t) =
        ENNReal.ofReal ((t^2*lam)⁻¹) • (planarEntranceMeasure hE).restrict V ∧
      ∀ {K : Set (Phase × ℝ)} {w : Phase × ℝ}, w ∈ K → UniqueDiffWithinAt ℝ K w →
        rellichCartesianPoint w ∈ V₀ → ⟪rellichCartesianPoint w-c,n⟫_ℝ = 0 →
        (∀ᶠ u in 𝓝[K] w, 0 ≤ ⟪rellichCartesianPoint u-c,n⟫_ℝ) →
        ‖cartDerivativeVector (fderivWithin ℝ
          (r42PostSitePotential E o t lam ∘ rellichCartesianPoint) K w)‖ =
            fderiv ℝ G (rellichCartesianPoint w) (affineFaceNormal L) := by
  let S := r42SiteDilation o t
  let V := ball (S c) (R/4)
  let V₀ := S ⁻¹' V
  have hVV : V ⊆ ball (S c) R := ball_subset_ball (by linarith)
  have hV₀ : IsOpen V₀ := isOpen_ball.preimage (by unfold S r42SiteDilation; fun_prop)
  obtain ⟨L,hL⟩ := exists_affineFaceNormal_eq hn
  obtain ⟨g,hg,hgEq⟩ := exists_smooth_planarFluxPotential_of_halfBall hE hUpper hLower hR hn
    (fun z hz ↦ by simpa only [plateHeight_apply] using hHalf z hz)
  let G := fun y ↦ g (S y) / (t*lam)
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hS : ContDiff ℝ 2 S := by unfold S r42SiteDilation; fun_prop
  have hG : ContDiff ℝ 2 G := (hg₂.comp hS).div_const _
  have hGagree (y : Space) (hy : y ∈ V₀) (hyn : 0 ≤ ⟪y-c,n⟫_ℝ) :
      G y = r42PostSitePotential E o t lam y := by
    have h := hgEq (show S y ∈ closedBall (S c) (R/4) ∩
        {x | 0 ≤ plateHeight n (x-S c)} from
      ⟨ball_subset_closedBall hy, by
        rw [mem_ofPred_eq, plateHeight_apply, r42_siteDilation_planeHeight]
        exact mul_nonneg ht.le hyn⟩)
    exact congrArg (fun x : ℝ ↦ x / (t*lam)) h
  have hGzero (y : Space) (hy : y ∈ V₀) (hyn : ⟪y-c,n⟫_ℝ = 0) : G y = 0 := by
    rw [hGagree y hy hyn.ge]
    apply r42PostSitePotential_zero hE o t lam
    intro hDy
    have hp := (hHalf (S y) (hVV hy)).mp hDy
    rw [r42_siteDilation_planeHeight, hyn, mul_zero] at hp
    exact (lt_irrefl _ hp)
  refine ⟨L,G,hL,hG,?_,?_⟩
  · apply r42_actual_normalized_entrance_restrict_affineFace hE isOpen_ball hUpper hLower
      o c ht hlam L _ hg₂ _
    · intro z hz
      rw [hL]
      exact hHalf z (hVV hz)
    · intro z hz
      apply hgEq
      refine ⟨ball_subset_closedBall hz.1, ?_⟩
      simpa only [mem_ofPred_eq, plateHeight_apply, hL] using hz.2
  · intro K w hw hK hW hZero hClosed
    let y := rellichCartesianPoint w
    have hW' : y ∈ V₀ := hW
    have hD : DifferentiableAt ℝ G y := hG.differentiable (by norm_num) y
    have hCart : Continuous rellichCartesianPoint := by
      rw [← funext r42CartesianCLM_eq]
      exact r42CartesianCLM.continuous
    have hNear : ∀ᶠ v in 𝓝 w, rellichCartesianPoint v ∈ V₀ :=
      hCart.continuousAt.tendsto (hV₀.mem_nhds hW')
    have hEqG : r42PostSitePotential E o t lam ∘ rellichCartesianPoint =ᶠ[𝓝[K] w]
        G ∘ rellichCartesianPoint := by
      filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,hClosed] with v hv hn
      exact (hGagree _ hv hn).symm
    have hPlaneEq : {v | ⟪v-y,n⟫_ℝ = 0} = {v | ⟪v-c,n⟫_ℝ = 0} := by
      ext v
      change ⟪v-y,n⟫_ℝ = 0 ↔ ⟪v-c,n⟫_ℝ = 0
      rw [show v-c = (v-y)+(y-c) by abel, inner_add_left, hZero, add_zero]
    have hZeroG : ∀ᶠ v in 𝓝[{v | ⟪v-y,n⟫_ℝ = 0}] y, G v = 0 := by
      rw [hPlaneEq]
      have hv : ∀ᶠ v in 𝓝 y, v ∈ V₀ := hV₀.mem_nhds hW'
      filter_upwards [hv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hvi
      exact hGzero v hv hvi
    have hPos : 0 ≤ fderiv ℝ G y n := by
      apply fderiv_apply_nonneg_of_eventually_nonneg_ray hD (hGzero y hW' hZero)
      have hRay : ∀ᶠ s : ℝ in 𝓝 0, y+s • n ∈ V₀ :=
        (show Continuous (fun s : ℝ ↦ y+s • n) by fun_prop).continuousAt.tendsto
          (hV₀.mem_nhds (by simpa using hW'))
      filter_upwards [hRay.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hspos
      have hh : ⟪y+s • n-c,n⟫_ℝ = s := by
        rw [add_sub_right_comm, inner_add_left, hZero, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      rw [hGagree _ hs (by rw [hh]; exact (show (0 : ℝ) < s from hspos).le)]
      apply div_nonneg (planarFluxPotential_nonneg hE hUpper hLower _) (mul_nonneg ht.le hlam.le)
    rw [hL]
    exact r42_oneSided_flux_eq_of_flat_extension hw hK hn hD hEqG hZeroG hPos

#print axioms r42_actual_face_entrance_and_trace

#print axioms r42_fderiv_norm_eq_inward_of_flat_zero
#print axioms r42_oneSided_flux_eq_of_flat_extension

end

end ABG4.Periodic
