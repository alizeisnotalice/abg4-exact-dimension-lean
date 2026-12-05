module

public import ABG4.RellichR42FarStageCap

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

noncomputable section

/-- An actual unit inward derivative along a ray on the fluid side is
bounded by the square of the one-sided Cartesian gradient. The only
smooth extension needed is the local affine continuation. -/
theorem r42_far_ray_square_le_trace
    {K : Set (Phase × ℝ)} {w : Phase × ℝ} {U : Space → ℝ} {g : Phase × ℝ → ℝ}
    {n : Space} {q : ℝ} (hn : ‖n‖ = 1)
    (hw : w ∈ K) (hK : UniqueDiffWithinAt ℝ K w)
    (hg : ContDiffAt ℝ 2 g w)
    (hAgree : g =ᶠ[𝓝[K] w] siteGraphCorrection U (fun _ ↦ 0))
    (hRay : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, cartCoordinates (rellichCartesianPoint w+s • n) ∈ K)
    (hq : HasDerivWithinAt (fun s : ℝ ↦ U (rellichCartesianPoint w+s • n)) q (Ici 0) 0) :
    q^2 ≤ cartGradSqWithin K (siteGraphCorrection U (fun _ ↦ 0)) w := by
  let F (s : ℝ) := rellichCartesianPoint w+s • n
  let G := g ∘ cartCoordinates
  have hF : HasDerivAt F n 0 := by
    simpa [F] using ((hasDerivAt_id (0:ℝ)).smul_const n).const_add (rellichCartesianPoint w)
  have hGw : DifferentiableAt ℝ G (rellichCartesianPoint w) := by
    have h := (hg.differentiableAt (by norm_num))
    rw [← cartCoordinates_rellichCartesianPoint w] at h
    exact h.comp _ cartCoordinates.differentiableAt
  have hDeriv : HasDerivAt (G ∘ F) (fderiv ℝ G (rellichCartesianPoint w) n) 0 := by
    exact hGw.hasFDerivAt.comp_hasDerivAt_of_eq 0 hF (by simp [F])
  have hLim : Tendsto (cartCoordinates ∘ F) (𝓝[Ici 0] (0:ℝ)) (𝓝[K] w) := by
    rw [nhdsWithin]
    apply tendsto_inf.2
    exact ⟨by
      have he : (cartCoordinates ∘ F) 0 = w := by
        simp only [comp_apply,F,zero_smul,add_zero,cartCoordinates_rellichCartesianPoint]
      have hC : Continuous (cartCoordinates ∘ F) := cartCoordinates.continuous.comp
        (show Continuous F by dsimp [F]; fun_prop)
      exact he ▸ hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      tendsto_principal.2 hRay⟩
  have hEq : (G ∘ F) =ᶠ[𝓝[Ici 0] (0:ℝ)] (fun s ↦ -U (F s)) := by
    filter_upwards [hLim.eventually hAgree] with s hs
    change g ((cartCoordinates ∘ F) s) = -U (F s)
    rw [hs, siteGraphCorrection, comp_apply, rellichCartesianPoint_cartCoordinates, zero_sub]
  have hDeriv' := hDeriv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq.symm self_mem_Ici
  have hIdent := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hDeriv' hq.neg
  have hnorm : |fderiv ℝ G (rellichCartesianPoint w) n| ≤ ‖∇ G (rellichCartesianPoint w)‖ := by
    rw [r42Norm_gradient_eq_fderiv, ← Real.norm_eq_abs]
    exact ((fderiv ℝ G (rellichCartesianPoint w)).le_opNorm n).trans_eq (by rw [hn,mul_one])
  have hSq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hnorm
  rw [sq_abs, hIdent, neg_sq] at hSq
  exact hSq.trans_eq (by
    rw [← r42Site_cartGradSq_eq_norm_gradient_at _ (by simpa only [cartCoordinates_rellichCartesianPoint] using hg.differentiableAt (by norm_num)),
      cartCoordinates_rellichCartesianPoint]
    have he : fderivWithin ℝ (siteGraphCorrection U (fun _ ↦ 0)) K w = fderiv ℝ g w := by
      exact ((hg.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        hAgree.symm (hAgree.eq_of_nhdsWithin hw).symm).fderivWithin hK
    simp only [cartGradSq, cartGradSqWithin, cartPartial, he])

#print axioms r42_far_ray_square_le_trace

end

end ABG4.Periodic
