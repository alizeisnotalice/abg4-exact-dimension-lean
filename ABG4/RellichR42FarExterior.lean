module

public import ABG4.PhysicalFarFlux
public import ABG4.RellichR42PostSitePotential

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalFarFlux ABG4.PhysicalFarGreen ABG4.PhysicalPotentialCorrection
open ABG4.ReflectedKernel Filter Harmonic InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology

noncomputable section

theorem r42Normal_eq_farPole : r42Normal = pole 1 := by
  rw [r42Normal, EuclideanSpace.basisFun_apply]
  rfl

private theorem r42FarNormal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem r42FarHeight_eq (y : Space) : plateHeight r42Normal y = planarHeight y := by
  rw [plateHeight_apply, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp [planarHeight]

/-- The pulled-back old domain has a finite Brownian exit time from every
pole because the physical old domain is contained in a lower half-space. -/
theorem r42_oldSite_ae_finiteExit {D : Set Space} {H t : ℝ} (o : Space)
    (ht : 0 < t) (hLower : ∀ z ∈ D, -H ≤ planarHeight z) (x : Space) :
    ∀ᵐ w ∂euclideanWiener 3 x, exitTime (r42PostSiteDomain D o t) w ≠ ⊤ := by
  apply planar_ae_finiteExit x (H := (H+planarHeight o)/t)
  intro y hy
  have h := hLower (o+t • y) hy
  change -H ≤ o.ofLp 2+t*y.ofLp 2 at h
  rw [← neg_div, div_le_iff₀ ht]
  change -(H+o.ofLp 2) ≤ y.ofLp 2*t
  linarith

/-- The exterior inequalities use the actual site pullbacks of the old
and new Brownian potentials. The scale (t\lambda) is the same one used
in the near-site and bulk estimates. -/
theorem r42_actual_site_exterior_bulk
    {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ x ∈ frontier D ∩ E,
      ‖x - o‖ ≤ (355 / 1000 : ℝ) * t ∧ plateHeight r42Normal (x - o) = 0)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hDepth : ∀ x ∈ E, ‖x - o‖ ≤ (39 / 100 : ℝ) * t →
      -(2 * (Certificate.eps:ℝ) * t) < plateHeight r42Normal (x - o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    (hApproach : ∀ y ∈ frontier (r42PostSiteDomain D o t),
      HasExteriorNewtonApproach (r42PostSiteDomain D o t) y) :
    let A := r42PostSiteDomain D o t
    let U := r42PostSitePotential D o t lam
    let V := r42PostSitePotential E o t lam
    let G := brownianGreen3 A (pole (1/8))
    let M := traceBound D E (t*lam)
    0 ≤ M ∧ M < 2^13*(Certificate.eps:ℝ) ∧
      ∀ x ∈ A, (42/100:ℝ) < ‖x‖ →
        U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x := by
  let A := r42PostSiteDomain D o t
  let U := r42PostSitePotential D o t lam
  let V := r42PostSitePotential E o t lam
  let W := V - U
  let M := traceBound D E (t*lam)
  let F : Space ≃ₜ Space :=
    (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft o)
  have hF (y : Space) : F y = o+t • y := rfl
  have hLowerD : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy ↦ hLower y (hDE hy)
  obtain ⟨hM0, hM, hInner, hInserted⟩ := traceBound_lt_two_pow_thirteen_eps_of_physical_site
    hD hE hDE hUpper hLower hContD hContE hGraft o r42Normal r42FarNormal_norm ht hlam
    (by norm_num [Certificate.eps]) (by norm_num [Certificate.eps]) hTraceGeometry
    hOldGeometry hDepth hRight
  have hW0 (y : Space) : 0 ≤ W y := by
    by_cases hy : o+t • y ∈ D
    · exact (hInner _ hy).1
    · change 0 ≤ r42PostSitePotential E o t lam y - r42PostSitePotential D o t lam y
      rw [r42PostSitePotential_zero hD o t lam y hy, sub_zero]
      exact normalizedPotential_nonneg hE (hUpper.trans hDE) hLower (mul_pos ht hlam).le _
  have hWB (y : Space) : W y ≤ M := by
    by_cases hy : o+t • y ∈ D
    · exact (hInner _ hy).2
    · change r42PostSitePotential E o t lam y - r42PostSitePotential D o t lam y ≤ M
      rw [r42PostSitePotential_zero hD o t lam y hy, sub_zero]
      by_cases he : o+t • y ∈ E
      · exact (hInserted _ ⟨he, hy⟩).2
      · rw [r42PostSitePotential_zero hE o t lam y he]
        exact hM0
  have hWZero (y : Space) (hy : y ∈ frontier A) (hr : (355/1000:ℝ) < ‖y‖) : W y = 0 := by
    have hy' : F y ∈ frontier D := by
      change y ∈ F ⁻¹' frontier D
      rw [F.preimage_frontier]
      exact hy
    have hyD : F y ∉ D := fun hd ↦ hy'.2 (hD.interior_eq.symm ▸ hd)
    have hyE : F y ∉ E := by
      intro he
      have h := (hTraceGeometry (F y) ⟨hy', he⟩).1
      rw [hF, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
      exact (not_le_of_gt hr) (le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) ht)
    change r42PostSitePotential E o t lam y - r42PostSitePotential D o t lam y = 0
    rw [r42PostSitePotential_zero hD o t lam y hyD,
      r42PostSitePotential_zero hE o t lam y hyE, sub_zero]
  have hFlat (y : Space) (hy : y ∈ ball 0 (74/100)) :
      y ∈ A ↔ 0 < plateHeight (pole 1) y := by
    have hr : ‖y‖ ≤ (74/100:ℝ) := (show ‖y‖ < (74/100:ℝ) by
      simpa only [mem_ball, dist_zero_right] using hy).le
    have hrF : ‖F y - o‖ ≤ (74/100:ℝ)*t := by
      rw [hF, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
      exact mul_le_mul_of_nonneg_right hr ht.le
    change F y ∈ D ↔ _
    rw [hOldGeometry _ hrF, hF, add_sub_cancel_left, map_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left ht, r42Normal_eq_farPole]
  obtain ⟨hu, hu₀, hZero, hC, hLap⟩ :=
    oldSiteProfile_flat_data hD hUpper hLowerD hContD ht (mul_pos ht hlam) hOldGeometry
  have hDerivative := oldSiteProfile_normalizes_of_rightDerivative r42FarNormal_norm ht hlam hRight
    hu hu₀ hZero hC hLap
  have hNorm : HasDerivAt (fun s : ℝ ↦ oddHalfBallData (plateReflection (pole 1))
      (plateHeight (pole 1)) U (s • pole 1)) 1 0 := by
    rw [← r42Normal_eq_farPole]
    refine hDerivative.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 74/100 by norm_num)] with s hs
    have hn : ‖s • r42Normal‖ ≤ (74/100:ℝ) := by
      rw [norm_smul, r42FarNormal_norm, mul_one, Real.norm_eq_abs]
      exact (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hs :
        |s| < (74/100:ℝ)).le
    have hn' : ‖plateReflection r42Normal (s • r42Normal)‖ ≤ (74/100:ℝ) := by
      rw [(plateReflection r42Normal).norm_map]
      exact hn
    unfold oddHalfBallData
    split_ifs <;> rw [oldSiteProfile_eq_of_norm_le (by assumption)] <;> rfl
  have hA := r42PostSiteDomain_isOpen hD o t
  have hU := r42PostSitePotential_continuous hContD o t lam
  have hV := r42PostSitePotential_continuous hContE o t lam
  have hUH := r42PostSitePotential_harmonic hD hUpper hLowerD o ht.ne' lam
  have hVH := r42PostSitePotential_harmonic hE (hUpper.trans hDE) hLower o ht.ne' lam
  have hU3 := r42PostSitePotential_contDiffOn_three hD hUpper hLowerD o t lam
  have hV3 := (r42PostSitePotential_contDiffOn_three hE (hUpper.trans hDE) hLower o t lam).mono
    (show A ⊆ r42PostSiteDomain E o t from fun _ hx ↦ hDE hx)
  have hW3 : ContDiffOn ℝ 3 W A := hV3.sub hU3
  have hWLap (y : Space) (hy : y ∈ A) : (Δ W) y = 0 := by
    change (Δ (V-U)) y = 0
    rw [((hV3 y hy).contDiffAt (hA.mem_nhds hy) |>.of_le (by norm_num)).laplacian_sub
      ((hU3 y hy).contDiffAt (hA.mem_nhds hy) |>.of_le (by norm_num)),
      (hVH y (hDE hy)).2.self_of_nhds, (hUH y hy).2.self_of_nhds, sub_self]
  refine ⟨hM0, hM, fun x hx hxFar ↦ ⟨sub_nonneg.mp (hW0 x), ?_⟩⟩
  exact exterior_bulk_inequalities_of_site hA hFlat (r42_oldSite_ae_finiteExit o ht hLowerD)
    hApproach hM0 hU (fun y ↦ normalizedPotential_nonneg hD hUpper hLowerD (mul_pos ht hlam).le (F y))
    (r42PostSitePotential_zero hD o t lam) hU3 (fun y hy ↦ (hUH y hy).2.self_of_nhds)
    hNorm (hV.sub hU) hW0 hWB hW3 hWLap hWZero hx hxFar

#print axioms r42_oldSite_ae_finiteExit
#print axioms r42_actual_site_exterior_bulk

end

end ABG4.Periodic
