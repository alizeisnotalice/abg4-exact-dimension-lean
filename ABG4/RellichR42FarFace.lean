module

public import ABG4.RellichR42FarValues
public import ABG4.RellichSiteHarmonic
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarFlux ABG4.PhysicalFarGreen ABG4.PhysicalEntropyFar
open ABG4.ReflectedKernel ABG4.Rellich
open Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

private theorem r42_far_normal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem r42_far_height_normal (y : Space) : plateHeight r42Normal y = planarHeight y := by
  rw [plateHeight_apply, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp [planarHeight]

/-- The unit-site pullback retains positivity, the zero extension and
the regularity required to reflect the actual old and new profiles. -/
theorem r42_far_site_harmonic_data
    {D : Set Space} (hD : IsOpen D) (hConn : IsConnected D)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (hCont : Continuous (planarFluxPotential D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam) :=
  ⟨r42PostSiteDomain_isOpen hD o t, r42PostSitePotential_continuous hCont o t lam,
    r42PostSitePotential_harmonic hD hUpper hLower o ht.ne' lam,
    r42PostSitePotential_contDiffOn_three hD hUpper hLower o t lam,
    r42PostSitePotential_positive hD hConn hUpper hLower o ht hlam,
    r42PostSitePotential_zero hD o t lam⟩

/-- The actual normalized sites agree with the smooth one-sided
continuations used to compute all three far-boundary fluxes. -/
theorem r42_actual_shared_face_flux_oriented
    {D E : Set Space} (hD : IsOpen D) {K : ℝ}
    (hLower : ∀ y ∈ D, -K ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    {p c : Space} (L : Space ≃ₗᵢ[ℝ] Space) {R : ℝ} (hR : 0 < R)
    (hpD : p ∈ r42PostSiteDomain D o t) (hpFar : p ∉ ball c R)
    (hChartOld : ∀ x ∈ ball c R, x ∈ r42PostSiteDomain D o t ↔ 0 < ⟪x-c,affineFaceNormal L⟫_ℝ)
    (hChartNew : ∀ x ∈ ball c R, x ∈ r42PostSiteDomain E o t ↔ 0 < ⟪x-c,affineFaceNormal L⟫_ℝ)
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) p
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x) :
    ∃ O N B : Space → ℝ, ContDiff ℝ 2 O ∧ ContDiff ℝ 2 N ∧ ContDiff ℝ 2 B ∧
      EqOn O (r42PostSitePotential D o t lam)
        (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,affineFaceNormal L⟫_ℝ}) ∧
      EqOn N (r42PostSitePotential E o t lam)
        (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,affineFaceNormal L⟫_ℝ}) ∧
      (harmonicMeasure (r42PostSiteDomain D o t) p).restrict (ball c (R/4)) =
        (affineFaceDerivativeMeasure c L B).restrict (ball c (R/4)) ∧
      ∀ x ∈ ball c (R/4), (42/100:ℝ) < ‖x‖ → ⟪x-c,affineFaceNormal L⟫_ℝ = 0 →
        let qO := fderiv ℝ O x (affineFaceNormal L)
        let qN := fderiv ℝ N x (affineFaceNormal L)
        let b := fderiv ℝ B x (affineFaceNormal L)
        0 ≤ qO ∧ qO ≤ qN ∧ 0 ≤ b ∧ qN-qO ≤ 2^16*M*b ∧ b ≤ 2^16*qO ∧
          qN ≤ 2*qO ∧ qN-qO ≤ farIncrementCap*b := by
  let v := affineFaceNormal L
  have hSym (x : Space) : plateHeight v (x-c) = ⟪x-c,v⟫_ℝ := plateHeight_apply _ _
  have hxOld (x : Space) (hx : x ∈ ball c R) :
      x ∈ r42PostSiteDomain D o t ↔ 0 < plateHeight v (x-c) := by rw [hSym]; exact hChartOld x hx
  have hxNew (x : Space) (hx : x ∈ ball c R) :
      x ∈ r42PostSiteDomain E o t ↔ 0 < plateHeight v (x-c) := by rw [hSym]; exact hChartNew x hx
  obtain ⟨O, hO, hOeq⟩ :=
    exists_smooth_sitePotential_of_halfBall hOld hR (norm_affineFaceNormal L) hxOld
  obtain ⟨N, hN, hNeq⟩ :=
    exists_smooth_sitePotential_of_halfBall hNew hR (norm_affineFaceNormal L) hxNew
  have hOeq' : EqOn O (r42PostSitePotential D o t lam)
      (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,v⟫_ℝ}) :=
    fun x hx ↦ hOeq ⟨ball_subset_closedBall hx.1, by
      change 0 ≤ plateHeight v (x-c)
      rw [hSym]
      exact hx.2⟩
  have hNeq' : EqOn N (r42PostSitePotential E o t lam)
      (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,v⟫_ℝ}) :=
    fun x hx ↦ hNeq ⟨ball_subset_closedBall hx.1, by
      change 0 ≤ plateHeight v (x-c)
      rw [hSym]
      exact hx.2⟩
  have hO2 : ContDiff ℝ 2 O := hO.of_le (by simp)
  have hN2 : ContDiff ℝ 2 N := hN.of_le (by simp)
  have hEqual : R/2/2 = R/4 := by ring
  obtain ⟨B, hB, hDensity, hFlux⟩ := far_flux_of_site_on_affine_face_oriented hOld.isOpen L
    (r := R/2) (by positivity) (by linarith) hpD hpFar
    (r42_oldSite_ae_finiteExit o ht hLower _) hChartOld hM hO2 hN2
    (fun x hx hz ↦ by
      rw [hOeq' ⟨hEqual ▸ hx, hz.ge⟩]
      exact hOld.zero x (fun h ↦ hz.not_gt ((hChartOld _ (ball_subset_ball (by linarith) hx)).1 h)))
    (fun x hx hz ↦ by
      rw [hNeq' ⟨hEqual ▸ hx, hz.ge⟩]
      exact hNew.zero x (fun h ↦ hz.not_gt ((hChartNew _ (ball_subset_ball (by linarith) hx)).1 h)))
    (fun x hx ↦ hOeq' ⟨hEqual ▸ hx.1, (show 0 < ⟪x-c,v⟫_ℝ from hx.2).le⟩)
    (fun x hx ↦ hNeq' ⟨hEqual ▸ hx.1, (show 0 < ⟪x-c,v⟫_ℝ from hx.2).le⟩)
    (fun x hx ↦ (hOld.positive x hx).le) hBulk
  rw [hEqual] at hDensity hFlux
  exact ⟨O, N, B, hO2, hN2, hB, hOeq', hNeq', hDensity, hFlux⟩

/-- On a global exterior plane face the saturated old profile has
normalized inward derivative at least (1/\lambda). -/
theorem r42_oldSite_flux_floor_on_physical_plane
    {D : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    {c x : Space} (hc : planarHeight (o+t • x) = 0)
    {R : ℝ} (hx : x ∈ ball c R)
    {O : Space → ℝ} (hO : DifferentiableAt ℝ O x) (hO0 : O x = 0)
    (hAgree : ∀ y ∈ ball c R, 0 < planarHeight (o+t • y) →
      O y = r42PostSitePotential D o t lam y) :
    lam⁻¹ ≤ fderiv ℝ O x r42Normal := by
  let f : Space →L[ℝ] ℝ := lam⁻¹ • plateHeight r42Normal
  let g : Space → ℝ := fun y ↦ O y - f (y-x)
  have hf : HasFDerivAt (fun y ↦ f (y-x)) f x := by
    simpa only [map_sub] using f.hasFDerivAt.sub_const (f x)
  have hg : DifferentiableAt ℝ g x := hO.sub hf.differentiableAt
  have hgZero : g x = 0 := by simp [g, hO0]
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, x+s • r42Normal ∈ ball c R :=
    (show Continuous (fun s : ℝ ↦ x+s • r42Normal) by fun_prop).continuousAt.tendsto
      (isOpen_ball.mem_nhds (by simpa using hx))
  have hv : plateHeight r42Normal r42Normal = 1 := by
    rw [plateHeight_apply, real_inner_self_eq_norm_sq, r42_far_normal_norm, one_pow]
  have hNonnegative : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, 0 ≤ g (x+s • r42Normal) := by
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, 0 < s)] with s hs hsPos
    have hHeight : planarHeight (o+t • (x+s • r42Normal)) = t*s := by
      rw [← r42_far_height_normal] at hc ⊢
      rw [smul_add, ← add_assoc, map_add, hc, zero_add, map_smul, map_smul, hv]
      simp [smul_eq_mul]
    have hPos : 0 < planarHeight (o+t • (x+s • r42Normal)) := by rw [hHeight]; exact mul_pos ht hsPos
    have hFluid : o+t • (x+s • r42Normal) ∈ D := hUpper hPos
    have h := (outward_height_potential_bounds hD (fun _ hy ↦ hUpper hy) hLower hFluid).1
    change planarHeight (o+t • (x+s • r42Normal)) ≤
      planarFluxPotential D (o+t • (x+s • r42Normal)) at h
    rw [hHeight] at h
    dsimp [g]
    rw [hAgree _ hs hPos, add_sub_cancel_left]
    apply sub_nonneg.mpr
    have hdiv : (t*s)/(t*lam) ≤ r42PostSitePotential D o t lam (x+s • r42Normal) :=
      div_le_div_of_nonneg_right h (mul_pos ht hlam).le
    convert hdiv using 1
    dsimp [f]
    rw [map_smul, smul_apply, hv]
    simp only [smul_eq_mul, mul_one]
    field_simp
  have h := fderiv_apply_nonneg_of_eventually_nonneg_ray hg hgZero hNonnegative
  change 0 ≤ fderiv ℝ (O - fun y ↦ f (y-x)) x r42Normal at h
  rw [fderiv_sub hO hf.differentiableAt, sub_apply, hf.fderiv] at h
  simpa [f, hv, sub_nonneg] using h

/-- Clearance of the old axial pole gives a unit pointwise bound on
every larger cap centered on the exterior shared boundary. -/
theorem r42_oldGreen_lt_one_on_far_cap (D : Set Space) {z y : Space}
    (hz : (42/100:ℝ) ≤ ‖z‖) (hy : y ∈ closedBall z (1/512)) :
    brownianGreen3 D (pole (1/8)) y < 1 := by
  have hp : ‖pole (1/8)‖ = (1/8:ℝ) := by
    rw [pole, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hDist : (1/4:ℝ) ≤ dist y (pole (1/8)) := by
    have h₁ := dist_triangle z y 0
    have h₂ := dist_triangle y (pole (1/8)) 0
    rw [dist_zero_right, dist_zero_right, dist_comm z y] at h₁
    simp only [dist_zero_right, hp] at h₂
    linarith only [h₁, h₂, hz, mem_closedBall.mp hy]
  have hMul : 1 < 4*Real.pi*dist y (pole (1/8)) := by
    have h := mul_le_mul_of_nonneg_left hDist (show 0 ≤ 4*Real.pi by positivity)
    linarith [Real.pi_gt_three]
  apply (sub_le_self _ ENNReal.toReal_nonneg).trans_lt
  exact (div_lt_iff₀ (zero_lt_one.trans hMul)).mpr (by simpa using hMul)

/-- The axial specialization of the oriented estimate. -/
theorem r42_actual_shared_face_flux
    {D E : Set Space} (hD : IsOpen D) {K : ℝ}
    (hLower : ∀ y ∈ D, -K ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    {c : Space} (L : Space ≃ₗᵢ[ℝ] Space) {R : ℝ} (hR : 0 < R)
    (hpD : pole (1/8) ∈ r42PostSiteDomain D o t) (hpFar : pole (1/8) ∉ ball c R)
    (hChartOld : ∀ x ∈ ball c R, x ∈ r42PostSiteDomain D o t ↔ 0 < ⟪x-c,affineFaceNormal L⟫_ℝ)
    (hChartNew : ∀ x ∈ ball c R, x ∈ r42PostSiteDomain E o t ↔ 0 < ⟪x-c,affineFaceNormal L⟫_ℝ)
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) (pole (1/8))
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x) :
    ∃ O N B : Space → ℝ, ContDiff ℝ 2 O ∧ ContDiff ℝ 2 N ∧ ContDiff ℝ 2 B ∧
      EqOn O (r42PostSitePotential D o t lam)
        (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,affineFaceNormal L⟫_ℝ}) ∧
      EqOn N (r42PostSitePotential E o t lam)
        (ball c (R/4) ∩ {x | 0 ≤ ⟪x-c,affineFaceNormal L⟫_ℝ}) ∧
      (harmonicMeasure (r42PostSiteDomain D o t) (pole (1/8))).restrict (ball c (R/4)) =
        (affineFaceDerivativeMeasure c L B).restrict (ball c (R/4)) ∧
      ∀ x ∈ ball c (R/4), (42/100:ℝ) < ‖x‖ → ⟪x-c,affineFaceNormal L⟫_ℝ = 0 →
        let qO := fderiv ℝ O x (affineFaceNormal L)
        let qN := fderiv ℝ N x (affineFaceNormal L)
        let b := fderiv ℝ B x (affineFaceNormal L)
        0 ≤ qO ∧ qO ≤ qN ∧ 0 ≤ b ∧ qN-qO ≤ 2^16*M*b ∧ b ≤ 2^16*qO ∧
          qN ≤ 2*qO ∧ qN-qO ≤ farIncrementCap*b := by
  exact r42_actual_shared_face_flux_oriented hD hLower o ht hOld hNew L hR hpD hpFar
    hChartOld hChartNew hM hBulk

#print axioms r42_actual_shared_face_flux

#print axioms r42_actual_shared_face_flux_oriented
#print axioms r42_oldSite_flux_floor_on_physical_plane
#print axioms r42_oldGreen_lt_one_on_far_cap

end

end ABG4.Periodic
