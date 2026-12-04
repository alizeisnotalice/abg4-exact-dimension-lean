module

public import ABG4.PeriodicGenerator
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace ABG4.Periodic

open scoped ContDiff Gradient Laplacian
open InnerProductSpace

noncomputable abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev u : Phase × ℝ := ((1,0),0)
private abbrev v : Phase × ℝ := ((0,1),0)
private abbrev t : Phase × ℝ := ((0,0),1)
private noncomputable abbrev g (w : Phase × ℝ) : ℝ := G w.1 w.2

private theorem phaseCoordinates_apply_flux (x : Space) :
    phaseCoordinates x = (phase x, x 2) := by
  simp [phaseCoordinates, phase]
  ring

private theorem physicalG_smooth_flux {n : ℕ∞ω} : ContDiff ℝ n physicalG := by
  have h : physicalG = g ∘ phaseCoordinates := by
    funext x
    rw [Function.comp_apply, phaseCoordinates_apply_flux, physicalG_eq]
  rw [h]
  exact G_smooth.comp phaseCoordinates.contDiff

private theorem gradient_component (x : Space) (i : Fin 3) :
    gradient physicalG x i = fderiv ℝ physicalG x (e i) := by
  simpa only [e, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] using
    (inner_gradient_left (f := physicalG) (x := x) (y := e i))

private theorem gradient_component_smooth (i : Fin 3) {n : ℕ∞ω} :
    ContDiff ℝ n (fun x : Space => gradient physicalG x i) := by
  simp only [gradient_component]
  exact ((physicalG_smooth_flux (n := n+1)).fderiv_right (m := n) le_rfl).clm_apply
    contDiff_const

private theorem gradient_smooth_flux {n : ℕ∞ω} : ContDiff ℝ n (gradient physicalG) := by
  unfold gradient
  exact (toDual ℝ Space).symm.contDiff.comp
    ((physicalG_smooth_flux (n := n+1)).fderiv_right (m := n) le_rfl)

private theorem gradient_component_fderiv (x d : Space) (i : Fin 3) :
    fderiv ℝ (fun y : Space => gradient physicalG y i) x d =
      fderiv ℝ (fderiv ℝ physicalG) x d (e i) := by
  simp only [gradient_component]
  have hd := ((physicalG_smooth_flux (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num : (1 : ℕ∞ω) ≠ 0) x
  rw [fderiv_clm_apply hd (differentiableAt_const (e i))]
  simp

/-- The divergence in the orthonormal physical coordinates. -/
noncomputable def physicalDivergence (F : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y : Space => F y i) x (e i)

/-- The Rellich field for the vertical translation of the periodic potential. -/
noncomputable def physicalRellichFlux (x : Space) : Space :=
  ‖gradient physicalG x‖^2 • e 2 -
    (2 * gradient physicalG x 2) • gradient physicalG x

theorem physicalGradient_divergence (x : Space) :
    physicalDivergence (gradient physicalG) x = 0 := by
  have h := ((physicalG_harmonic x (Set.mem_univ x)).2).self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)] at h
  simpa only [physicalDivergence, gradient_component_fderiv, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply, e]
    using h

private theorem physicalNormSq_smooth {n : ℕ∞ω} :
    ContDiff ℝ n (fun x : Space => ‖gradient physicalG x‖^2) := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact ContDiff.sum fun i _ => (gradient_component_smooth i).pow 2

private theorem physicalRellichFlux_smooth {n : ℕ∞ω} :
    ContDiff ℝ n physicalRellichFlux := by
  exact (physicalNormSq_smooth.smul contDiff_const).sub
    ((contDiff_const.mul (gradient_component_smooth 2)).smul gradient_smooth_flux)

private theorem physicalNormSq_fderiv (x d : Space) :
    fderiv ℝ (fun y : Space => ‖gradient physicalG y‖^2) x d =
      ∑ i : Fin 3, 2 * gradient physicalG x i *
        fderiv ℝ (fun y : Space => gradient physicalG y i) x d := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ
      (fun y : Space => gradient physicalG y i ^ 2) x := fun i _ =>
    ((gradient_component_smooth i (n := 1)).differentiable (by norm_num) x).pow 2
  rw [fderiv_fun_sum h]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_pow 2 ((gradient_component_smooth i (n := 1)).differentiable (by norm_num) x)]
  simp

private theorem physicalRellichFlux_component (y : Space) (i : Fin 3) :
    physicalRellichFlux y i =
      ‖gradient physicalG y‖^2 * e 2 i - (2 * gradient physicalG y 2) * gradient physicalG y i :=
by simp [physicalRellichFlux, smul_eq_mul]

private theorem physicalRellichFlux_component_fderiv (x d : Space) (i : Fin 3) :
    fderiv ℝ (fun y : Space => physicalRellichFlux y i) x d =
      fderiv ℝ (fun y : Space => ‖gradient physicalG y‖^2) x d * e 2 i -
      (2 * fderiv ℝ (fun y : Space => gradient physicalG y 2) x d * gradient physicalG x i +
        2 * gradient physicalG x 2 * fderiv ℝ (fun y : Space => gradient physicalG y i) x d) := by
  let N : Space → ℝ := fun y => ‖gradient physicalG y‖^2
  let V : Space → ℝ := fun y => gradient physicalG y 2
  let A : Space → ℝ := fun y => gradient physicalG y i
  have hN : DifferentiableAt ℝ N x := (physicalNormSq_smooth (n := 1)).differentiable (by norm_num) x
  have hV : DifferentiableAt ℝ V x :=
    (gradient_component_smooth 2 (n := 1)).differentiable (by norm_num) x
  have hA : DifferentiableAt ℝ A x :=
    (gradient_component_smooth i (n := 1)).differentiable (by norm_num) x
  simp only [physicalRellichFlux_component]
  change fderiv ℝ (fun y => N y * e 2 i - (2 * V y) * A y) x d = _
  have h := (hN.hasFDerivAt.mul_const (e 2 i)).sub
    ((hV.hasFDerivAt.const_mul 2).mul hA.hasFDerivAt)
  have hd := congrArg (fun L : Space →L[ℝ] ℝ => L d) h.fderiv
  change fderiv ℝ (fun y => N y * e 2 i - (2 * V y) * A y) x d = _ at hd
  rw [hd]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

theorem physicalRellichFlux_divergence (x : Space) :
    physicalDivergence physicalRellichFlux x = 0 := by
  have hsymm := (physicalG_smooth_flux (n := 2)).contDiffAt (x := x)
    |>.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hgrad := physicalGradient_divergence x
  rw [physicalDivergence, Fin.sum_univ_three] at hgrad
  simp only [physicalDivergence, physicalRellichFlux_component_fderiv, Fin.sum_univ_three]
  norm_num [e]
  rw [physicalNormSq_fderiv, Fin.sum_univ_three]
  simp only [gradient_component_fderiv] at hgrad ⊢
  rw [hsymm.eq (e 0) (e 2), hsymm.eq (e 1) (e 2)]
  linear_combination -(2 * gradient physicalG x 2) * hgrad

/-- The three coordinate derivatives of the phase components. -/
noncomputable def phaseDivergence (U V Z : Phase × ℝ → ℝ) (w : Phase × ℝ) : ℝ :=
  fderiv ℝ U w ((1,0),0) + fderiv ℝ V w ((0,1),0) + fderiv ℝ Z w ((0,0),1)

noncomputable def gradientFluxU (w : Phase × ℝ) : ℝ := phaseU w.1 w.2 - phaseV w.1 w.2 / 2
noncomputable def gradientFluxV (w : Phase × ℝ) : ℝ := phaseV w.1 w.2 - phaseU w.1 w.2 / 2
noncomputable def gradientFluxZ (w : Phase × ℝ) : ℝ := vertical w.1 w.2

noncomputable def rellichFluxU (w : Phase × ℝ) : ℝ :=
  -2 * vertical w.1 w.2 * gradientFluxU w
noncomputable def rellichFluxV (w : Phase × ℝ) : ℝ :=
  -2 * vertical w.1 w.2 * gradientFluxV w
noncomputable def rellichFluxZ (w : Phase × ℝ) : ℝ :=
  Q w.1 w.2 - 2 * vertical w.1 w.2 ^ 2

theorem gradientFluxU_smooth {n : ℕ∞ω} : ContDiff ℝ n gradientFluxU :=
  (partial_smooth u).sub ((partial_smooth v).div_const 2)

theorem gradientFluxV_smooth {n : ℕ∞ω} : ContDiff ℝ n gradientFluxV :=
  (partial_smooth v).sub ((partial_smooth u).div_const 2)

theorem gradientFluxZ_smooth {n : ℕ∞ω} : ContDiff ℝ n gradientFluxZ := partial_smooth t

theorem rellichFluxU_smooth {n : ℕ∞ω} : ContDiff ℝ n rellichFluxU :=
  (contDiff_const.mul gradientFluxZ_smooth).mul gradientFluxU_smooth

theorem rellichFluxV_smooth {n : ℕ∞ω} : ContDiff ℝ n rellichFluxV :=
  (contDiff_const.mul gradientFluxZ_smooth).mul gradientFluxV_smooth

theorem rellichFluxZ_smooth {n : ℕ∞ω} : ContDiff ℝ n rellichFluxZ := by
  exact (((gradientFluxZ_smooth.pow 2).add (gradientFluxU_smooth.pow 2)).add
    (contDiff_const.mul ((partial_smooth v).pow 2))).sub
    (contDiff_const.mul (gradientFluxZ_smooth.pow 2))

private theorem directional_translate (d : Phase × ℝ) (p : Phase) (z : ℝ) (i j : ℤ) :
    directional d (p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)) z =
      directional d p z := by
  let a : Phase × ℝ := (((i : ℝ)*(2*Real.pi), (j : ℝ)*(2*Real.pi)), 0)
  have hg : (fun w : Phase × ℝ => g (w + a)) = g := by
    funext ⟨⟨p₁,p₂⟩,h⟩
    simpa [g, a, Prod.mk_add_mk] using G_translate (p₁,p₂) h i j
  have hd := ((G_smooth (n := 1)).differentiable (by norm_num) ((p,z)+a)).hasFDerivAt
  have h := (hd.comp (p,z) ((hasFDerivAt_id (p,z)).add_const a)).fderiv
  change fderiv ℝ (fun w : Phase × ℝ => g (w + a)) (p,z) = _ at h
  rw [hg] at h
  rcases p with ⟨p₁,p₂⟩
  simpa [directional, a, Prod.mk_add_mk, ContinuousLinearMap.comp_id] using
    (congrArg (fun L : (Phase × ℝ) →L[ℝ] ℝ => L d) h).symm

theorem phaseU_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    phaseU (p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)) z = phaseU p z :=
  directional_translate u p z i j

theorem phaseV_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    phaseV (p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)) z = phaseV p z :=
  directional_translate v p z i j

theorem gradientFluxU_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    gradientFluxU ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      gradientFluxU (p,z) := by
  simp only [gradientFluxU, phaseU_translate, phaseV_translate]

theorem gradientFluxV_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    gradientFluxV ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      gradientFluxV (p,z) := by
  simp only [gradientFluxV, phaseU_translate, phaseV_translate]

theorem gradientFluxZ_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    gradientFluxZ ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      gradientFluxZ (p,z) := vertical_translate p z i j

theorem rellichFluxU_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    rellichFluxU ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      rellichFluxU (p,z) := by
  simp only [rellichFluxU, vertical_translate, gradientFluxU_translate]

theorem rellichFluxV_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    rellichFluxV ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      rellichFluxV (p,z) := by
  simp only [rellichFluxV, vertical_translate, gradientFluxV_translate]

theorem rellichFluxZ_translate (p : Phase) (z : ℝ) (i j : ℤ) :
    rellichFluxZ ((p.1 + (i : ℝ)*(2*Real.pi), p.2 + (j : ℝ)*(2*Real.pi)), z) =
      rellichFluxZ (p,z) := by
  simp only [rellichFluxZ, Q, vertical_translate, phaseU_translate, phaseV_translate]

noncomputable def phaseProjectionU : (Phase × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)

noncomputable def phaseProjectionV : (Phase × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Phase ℝ)

noncomputable def phaseProjectionZ : (Phase × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ Phase ℝ

/-- The inverse linear change from reciprocal phase coordinates to physical coordinates. -/
noncomputable def physicalCoordinates : (Phase × ℝ) →L[ℝ] Space :=
  phaseProjectionU.smulRight (e 0) +
    ((√(3:ℝ))⁻¹ • phaseProjectionU + (2 / √(3:ℝ)) • phaseProjectionV).smulRight (e 1) +
    phaseProjectionZ.smulRight (e 2)

theorem phaseCoordinates_physicalCoordinates (w : Phase × ℝ) :
    phaseCoordinates (physicalCoordinates w) = w := by
  have hs : (√(3:ℝ)) ≠ 0 := by positivity
  rw [phaseCoordinates_apply_flux]
  rcases w with ⟨⟨a,b⟩,c⟩
  simp [phase, physicalCoordinates, phaseProjectionU, phaseProjectionV, phaseProjectionZ,
    e, smul_eq_mul]
  field_simp
  ring

private theorem physicalCoordinates_u :
    physicalCoordinates u = e 0 + (√(3:ℝ))⁻¹ • e 1 := by
  simp [physicalCoordinates, phaseProjectionU, phaseProjectionV, phaseProjectionZ, u]

private theorem physicalCoordinates_v :
    physicalCoordinates v = (2 / √(3:ℝ)) • e 1 := by
  simp [physicalCoordinates, phaseProjectionU, phaseProjectionV, phaseProjectionZ, v]

private theorem physicalCoordinates_t : physicalCoordinates t = e 2 := by
  simp [physicalCoordinates, phaseProjectionU, phaseProjectionV, phaseProjectionZ, t]

/-- The field with vectors transported by the same constant linear map as points. -/
noncomputable def phasePushforward (F : Space → Space) (w : Phase × ℝ) : Phase × ℝ :=
  phaseCoordinates (F (physicalCoordinates w))

private theorem fderiv_component (F : Space → Space) (x d : Space)
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    fderiv ℝ (fun y => F y i) x d = fderiv ℝ F x d i := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  exact congrArg (fun A : Space →L[ℝ] ℝ => A d)
    (L.hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- Divergence is invariant under this constant linear change of coordinates. -/
theorem phaseDivergence_pushforward (F : Space → Space) (w : Phase × ℝ)
    (hF : DifferentiableAt ℝ F (physicalCoordinates w)) :
    phaseDivergence (fun q => (phasePushforward F q).1.1)
      (fun q => (phasePushforward F q).1.2) (fun q => (phasePushforward F q).2) w =
      physicalDivergence F (physicalCoordinates w) := by
  let D := fderiv ℝ F (physicalCoordinates w)
  have hP : HasFDerivAt (phasePushforward F) (phaseCoordinates ∘L D ∘L physicalCoordinates) w :=
    phaseCoordinates.hasFDerivAt.comp w (hF.hasFDerivAt.comp w physicalCoordinates.hasFDerivAt)
  have hu := congrArg (fun A : (Phase × ℝ) →L[ℝ] ℝ => A u)
    (phaseProjectionU.hasFDerivAt.comp w hP).fderiv
  have hv := congrArg (fun A : (Phase × ℝ) →L[ℝ] ℝ => A v)
    (phaseProjectionV.hasFDerivAt.comp w hP).fderiv
  have ht := congrArg (fun A : (Phase × ℝ) →L[ℝ] ℝ => A t)
    (phaseProjectionZ.hasFDerivAt.comp w hP).fderiv
  change fderiv ℝ (fun q => (phasePushforward F q).1.1) w u =
    (phaseCoordinates (D (physicalCoordinates u))).1.1 at hu
  change fderiv ℝ (fun q => (phasePushforward F q).1.2) w v =
    (phaseCoordinates (D (physicalCoordinates v))).1.2 at hv
  change fderiv ℝ (fun q => (phasePushforward F q).2) w t =
    (phaseCoordinates (D (physicalCoordinates t))).2 at ht
  have hs : (√(3:ℝ)) ≠ 0 := by positivity
  rw [phaseDivergence, hu, hv, ht, physicalCoordinates_u, physicalCoordinates_v,
    physicalCoordinates_t]
  simp only [physicalDivergence, Fin.sum_univ_three, fderiv_component F _ _ hF]
  simp only [phaseCoordinates_apply_flux, phase]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, D]
  field_simp
  ring

private theorem gradient_components (x : Space) :
    let p := phase x
    let z := x 2
    gradient physicalG x 0 = phaseU p z - phaseV p z/2 ∧
      gradient physicalG x 1 = (√(3:ℝ)/2) * phaseV p z ∧
      gradient physicalG x 2 = vertical p z := by
  have h0 : phaseCoordinates (e 0) = u - (1/2 : ℝ) • v := by
    rw [phaseCoordinates_apply_flux]
    norm_num [phase, e, u, v]
  have h1 : phaseCoordinates (e 1) = (√(3:ℝ)/2) • v := by
    rw [phaseCoordinates_apply_flux]
    norm_num [phase, e, v]
  have h2 : phaseCoordinates (e 2) = t := by
    rw [phaseCoordinates_apply_flux]
    norm_num [phase, e, t]
  dsimp only
  simp only [gradient_component, physicalG_fderiv, ContinuousLinearMap.comp_apply,
    h0, h1, h2, map_sub, map_smul, smul_eq_mul, phaseU, phaseV, vertical, directional, u, v, t]
  simp only [and_true]
  ring

theorem phasePushforward_gradient (w : Phase × ℝ) :
    phasePushforward (gradient physicalG) w =
      ((gradientFluxU w, gradientFluxV w), gradientFluxZ w) := by
  let x := physicalCoordinates w
  have h := phaseCoordinates_physicalCoordinates w
  change phaseCoordinates x = _ at h
  rw [phaseCoordinates_apply_flux] at h
  obtain ⟨ha, hb, hc⟩ := gradient_components x
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  change phaseCoordinates (gradient physicalG x) = _
  rw [phaseCoordinates_apply_flux]
  change (((gradient physicalG x 0), -gradient physicalG x 0/2 +
    √(3:ℝ)*gradient physicalG x 1/2), gradient physicalG x 2) = _
  simp only [ha, hb, hc, ← h, gradientFluxU, gradientFluxV, gradientFluxZ]
  congr 2
  linear_combination phaseV (phase x) (x 2)/4 * hs

theorem phasePushforward_rellich (w : Phase × ℝ) :
    phasePushforward physicalRellichFlux w = ((rellichFluxU w, rellichFluxV w), rellichFluxZ w) := by
  let x := physicalCoordinates w
  have hx : (phase x, x 2) = w := by
    rw [← phaseCoordinates_apply_flux, phaseCoordinates_physicalCoordinates]
  have h2 : phaseCoordinates (e 2) = t := by
    rw [phaseCoordinates_apply_flux]
    norm_num [phase, e, t]
  have hz := (gradient_components x).2.2
  have hQ := Q_eq_physical_gradient x
  have h := phasePushforward_gradient w
  change phaseCoordinates (gradient physicalG x) = _ at h
  change phaseCoordinates (physicalRellichFlux x) = _
  rw [physicalRellichFlux, map_sub, map_smul, map_smul, h2, h, ← hQ, hz, ← hx]
  simp [rellichFluxU, rellichFluxV, rellichFluxZ, gradientFluxZ, t, pow_two]
  ring

theorem gradientFlux_divergence (w : Phase × ℝ) :
    phaseDivergence gradientFluxU gradientFluxV gradientFluxZ w = 0 := by
  have h := phaseDivergence_pushforward (gradient physicalG) w
    ((gradient_smooth_flux (n := 1)).differentiable (by norm_num) _)
  simpa only [phasePushforward_gradient, physicalGradient_divergence] using h

theorem rellichFlux_divergence (w : Phase × ℝ) :
    phaseDivergence rellichFluxU rellichFluxV rellichFluxZ w = 0 := by
  have h := phaseDivergence_pushforward physicalRellichFlux w
    ((physicalRellichFlux_smooth (n := 1)).differentiable (by norm_num) _)
  simpa only [phasePushforward_rellich, physicalRellichFlux_divergence] using h

end ABG4.Periodic
