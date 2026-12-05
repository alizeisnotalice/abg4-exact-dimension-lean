module

public import ABG4.RellichR42FarFace

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarFlux ABG4.PhysicalFarGreen ABG4.PhysicalEntropyFar ABG4.PhysicalLongLag
open ABG4.PhysicalEntropyNear ABG4.Rellich
open Filter Function Harmonic MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

/-- Disjoint relative interiors of affine pieces of the shared exterior
boundary, with each piece assigned to one of its available face charts. -/
structure R42FarAtlas (A E : Set Space) where
  patch : ℕ → Set Space
  center : ℕ → Space
  frame : ℕ → Space ≃ₗᵢ[ℝ] Space
  radius : ℕ → ℝ
  measurable_patch : ∀ i, MeasurableSet (patch i)
  disjoint_patch : Pairwise (Disjoint on patch)
  pos_radius : ∀ i, 0 < radius i
  pole_away : ∀ i, pole (1/8) ∉ ball (center i) (radius i)
  patch_geometry : ∀ i x, x ∈ patch i →
    x ∈ ball (center i) (radius i/4) ∧
    (42/100:ℝ) < ‖x‖ ∧ inner ℝ (x-center i) (affineFaceNormal (frame i)) = 0
  chart_old : ∀ i x, x ∈ ball (center i) (radius i) →
    (x ∈ A ↔ 0 < inner ℝ (x-center i) (affineFaceNormal (frame i)))
  chart_new : ∀ i x, x ∈ ball (center i) (radius i) →
    (x ∈ E ↔ 0 < inner ℝ (x-center i) (affineFaceNormal (frame i)))

def R42FarAtlas.area {A E : Set Space} (P : R42FarAtlas A E) : Measure Space :=
  Measure.sum (fun i ↦ (affineFaceArea (P.center i) (P.frame i)).restrict (P.patch i))

def R42FarAtlas.region {A E : Set Space} (P : R42FarAtlas A E) : Set Space := ⋃ i, P.patch i

theorem R42FarAtlas.measurable_region {A E : Set Space} (P : R42FarAtlas A E) :
    MeasurableSet P.region := MeasurableSet.iUnion P.measurable_patch

private theorem r42_far_atlas_mem_ae {A E : Set Space} (P : R42FarAtlas A E) :
    ∀ᵐ x ∂P.area, x ∈ P.region := by
  apply Measure.ae_sum_iff.2
  intro i
  exact (ae_restrict_mem (P.measurable_patch i)).mono fun x hx ↦ mem_iUnion.mpr ⟨i,hx⟩

private noncomputable def r42FarGlue {A E : Set Space} (P : R42FarAtlas A E)
    (f : ℕ → Space → ℝ) (x : Space) : ℝ := by
  classical
  exact if h : ∃ i, x ∈ P.patch i then f (Classical.choose h) x else 0

private theorem r42FarGlue_eq {A E : Set Space} (P : R42FarAtlas A E)
    {f : ℕ → Space → ℝ} {i : ℕ} {x : Space} (hx : x ∈ P.patch i) :
    r42FarGlue P f x = f i x := by
  rw [r42FarGlue, dite_eq_left ⟨i,hx⟩]
  congr 1
  by_contra hn
  exact (disjoint_left.mp (P.disjoint_patch hn) (Classical.choose_spec (show ∃ j, x ∈ P.patch j from ⟨i,hx⟩)) hx)

private theorem r42FarGlue_measurable {A E : Set Space} (P : R42FarAtlas A E)
    {f : ℕ → Space → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (r42FarGlue P f) := by
  intro U hU
  let Y := ⋃ i, P.patch i ∩ (f i ⁻¹' U)
  have hY : MeasurableSet Y := MeasurableSet.iUnion fun i ↦ (P.measurable_patch i).inter (hf i hU)
  have hEq : r42FarGlue P f ⁻¹' U = Y ∪ (P.regionᶜ ∩ (fun _ : Space ↦ (0:ℝ)) ⁻¹' U) := by
    ext x
    by_cases hx : ∃ i, x ∈ P.patch i
    · obtain ⟨i,hi⟩ := hx
      constructor
      · intro h
        change r42FarGlue P f x ∈ U at h
        rw [r42FarGlue_eq P hi] at h
        exact Or.inl (mem_iUnion.mpr ⟨i, hi, h⟩)
      · rintro (h | h)
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          change r42FarGlue P f x ∈ U
          rw [r42FarGlue_eq P hj.1]
          exact hj.2
        · exact (h.1 (mem_iUnion.mpr ⟨i,hi⟩)).elim
    · have hx' : x ∉ P.region := fun h ↦ hx (mem_iUnion.mp h)
      constructor
      · intro h
        right
        exact ⟨hx', by simpa only [mem_preimage, r42FarGlue, dite_eq_right hx] using h⟩
      · rintro (h | h)
        · obtain ⟨j,hj⟩ := mem_iUnion.mp h
          exact (hx ⟨j,hj.1⟩).elim
        · simpa only [mem_preimage, r42FarGlue, dite_eq_right hx] using h.2
  rw [hEq]
  exact hY.union (P.measurable_region.compl.inter (measurable_const hU))

/-- Pointwise fluxes and their physical Green exit-law identification
after gluing the actual affine charts. -/
structure R42FarFlux (σ ν : Measure Space) where
  old : Space → ℝ
  new : Space → ℝ
  green : Space → ℝ
  measurable_old : Measurable old
  measurable_new : Measurable new
  measurable_green : Measurable green
  old_nonneg : 0 ≤ᵐ[σ] old
  green_nonneg : 0 ≤ᵐ[σ] green
  compare : ∀ᵐ x ∂σ, old x ≤ new x ∧ new x ≤ 2*old x ∧
    new x-old x ≤ farIncrementCap*green x
  green_density : σ.withDensity (fun x ↦ ENNReal.ofReal (green x)) = ν

private theorem r42_atlas_density
    {A E : Set Space} (P : R42FarAtlas A E) {ν : Measure Space}
    {B : ℕ → Space → ℝ}
    (hDensity : ∀ i, ν.restrict (ball (P.center i) (P.radius i/4)) =
      (affineFaceDerivativeMeasure (P.center i) (P.frame i) (B i)).restrict
        (ball (P.center i) (P.radius i/4))) :
    let b := r42FarGlue P (fun i x ↦ fderiv ℝ (B i) x (affineFaceNormal (P.frame i)))
    P.area.withDensity (fun x ↦ ENNReal.ofReal (b x)) = ν.restrict P.region := by
  intro b
  rw [R42FarAtlas.area, withDensity_sum, R42FarAtlas.region,
    Measure.restrict_iUnion P.disjoint_patch P.measurable_patch]
  congr 1
  funext i
  let σ := affineFaceArea (P.center i) (P.frame i)
  let C := ball (P.center i) (P.radius i/4)
  have hSub : P.patch i ⊆ ball (P.center i) (P.radius i/4) := fun x hx ↦ (P.patch_geometry i x hx).1
  have hSlope : ∀ᵐ x ∂σ.restrict (P.patch i),
      ENNReal.ofReal (b x) = ENNReal.ofReal (fderiv ℝ (B i) x (affineFaceNormal (P.frame i))) :=
    (ae_restrict_mem (P.measurable_patch i)).mono fun _ hx ↦ congrArg ENNReal.ofReal (r42FarGlue_eq P hx)
  rw [withDensity_congr_ae hSlope, ← restrict_withDensity (P.measurable_patch i)]
  change (affineFaceDerivativeMeasure (P.center i) (P.frame i) (B i)).restrict (P.patch i) = _
  have h := congrArg (fun μ : Measure Space ↦ μ.restrict (P.patch i)) (hDensity i)
  simpa only [Measure.restrict_restrict_of_subset hSub] using h.symm

/-- Global far fluxes from the actual site potentials and old Green law.
Only affine face geometry is used to identify the densities and compare them.
The exterior original plane supplies the old-density floor. -/
theorem r42_actual_far_atlas_flux_with_domination_oriented
    {D E : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    {p : Space} (hpD : p ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    (hpAway : ∀ i, p ∉ ball (P.center i) (P.radius i))
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) p
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x)
    {K : Set Space}
    (hOuter : ∀ i x, x ∈ P.patch i → x ∉ K →
      affineFaceNormal (P.frame i) = r42Normal ∧ planarHeight (o+t • x) = 0) :
    ∃ f : R42FarFlux P.area
        ((harmonicMeasure (r42PostSiteDomain D o t) p).restrict P.region),
      (∀ᵐ x ∂P.area, x ∉ K → lam⁻¹ ≤ f.old x) ∧
      (∀ᵐ x ∂P.area, f.green x ≤ 2^16*f.old x) ∧
      ∀ i x, x ∈ P.patch i →
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential D o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.old x) (Ici 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential E o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.new x) (Ici 0) 0 := by
  choose O N B hO hN hB hOeq hNeq hDensity hFlux using fun i ↦
    r42_actual_shared_face_flux_oriented hD hLower o ht hOld hNew (P.frame i) (P.pos_radius i)
      hpD (hpAway i) (P.chart_old i) (P.chart_new i) hM hBulk
  let qO := r42FarGlue P (fun i x ↦ fderiv ℝ (O i) x (affineFaceNormal (P.frame i)))
  let qN := r42FarGlue P (fun i x ↦ fderiv ℝ (N i) x (affineFaceNormal (P.frame i)))
  let b := r42FarGlue P (fun i x ↦ fderiv ℝ (B i) x (affineFaceNormal (P.frame i)))
  have hPoint i x (hx : x ∈ P.patch i) :
      0 ≤ qO x ∧ qO x ≤ qN x ∧ 0 ≤ b x ∧ b x ≤ 2^16*qO x ∧ qN x ≤ 2*qO x ∧ qN x-qO x ≤ farIncrementCap*b x := by
    have h := hFlux i x (P.patch_geometry i x hx).1 (P.patch_geometry i x hx).2.1
      (P.patch_geometry i x hx).2.2
    dsimp [qO,qN,b]
    rw [r42FarGlue_eq P hx, r42FarGlue_eq P hx, r42FarGlue_eq P hx]
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  have hPointAE : ∀ᵐ x ∂P.area,
      0 ≤ qO x ∧ qO x ≤ qN x ∧ 0 ≤ b x ∧ b x ≤ 2^16*qO x ∧ qN x ≤ 2*qO x ∧ qN x-qO x ≤ farIncrementCap*b x :=
    (r42_far_atlas_mem_ae P).mono fun x hx ↦
      let ⟨i,hi⟩ := mem_iUnion.mp hx
      hPoint i x hi
  refine ⟨⟨qO,qN,b, r42FarGlue_measurable P (fun i ↦ ((hO i).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.measurable),
    r42FarGlue_measurable P (fun i ↦ ((hN i).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.measurable),
    r42FarGlue_measurable P (fun i ↦ ((hB i).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.measurable),
    hPointAE.mono (fun _ h ↦ h.1), hPointAE.mono (fun _ h ↦ h.2.2.1),
    hPointAE.mono (fun _ h ↦ ⟨h.2.1,h.2.2.2.2⟩), r42_atlas_density P hDensity⟩, ?_, hPointAE.mono (fun _ h ↦ h.2.2.2.1), ?_⟩
  · refine (r42_far_atlas_mem_ae P).mono fun x hx hK ↦ ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hNormal,hHeight⟩ := hOuter i x hi hK
    obtain ⟨hBall,_,hPlate⟩ := P.patch_geometry i x hi
    have hSmall : ball (P.center i) (P.radius i/4) ⊆ ball (P.center i) (P.radius i) :=
      ball_subset_ball (by linarith [P.pos_radius i])
    have hxOut : x ∉ r42PostSiteDomain D o t := fun h ↦
      hPlate.not_gt ((P.chart_old i _ (hSmall hBall)).1 h)
    change lam⁻¹ ≤ qO x
    dsimp [qO]
    rw [r42FarGlue_eq P hi, hNormal]
    apply r42_oldSite_flux_floor_on_physical_plane hD hUpper hLower o ht hlam hHeight hBall
      ((hO i).differentiable (by norm_num) x)
    · rw [hOeq i ⟨hBall,hPlate.ge⟩]
      exact hOld.zero x hxOut
    · intro y hy hyHeight
      have hyD : y ∈ r42PostSiteDomain D o t := hUpper hyHeight
      exact hOeq i ⟨hy, ((P.chart_old i _ (hSmall hy)).1 hyD).le⟩
  · intro i x hx
    obtain ⟨hBall,_,hPlate⟩ := P.patch_geometry i x hx
    change HasDerivWithinAt _ (qO x) _ _ ∧ HasDerivWithinAt _ (qN x) _ _
    dsimp [qO,qN]
    rw [r42FarGlue_eq P hx, r42FarGlue_eq P hx]
    exact ⟨hasDerivWithinAt_affineFace_inward_of_eqOn _ _ isOpen_ball hBall hPlate
      ((hO i).differentiable (by norm_num) _) (hOeq i),
      hasDerivWithinAt_affineFace_inward_of_eqOn _ _ isOpen_ball hBall hPlate
      ((hN i).differentiable (by norm_num) _) (hNeq i)⟩

theorem r42_actual_far_atlas_flux_oriented
    {D E : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    {p : Space} (hpD : p ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    (hpAway : ∀ i, p ∉ ball (P.center i) (P.radius i))
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) p
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x)
    {K : Set Space}
    (hOuter : ∀ i x, x ∈ P.patch i → x ∉ K →
      affineFaceNormal (P.frame i) = r42Normal ∧ planarHeight (o+t • x) = 0) :
    ∃ f : R42FarFlux P.area
        ((harmonicMeasure (r42PostSiteDomain D o t) p).restrict P.region),
      (∀ᵐ x ∂P.area, x ∉ K → lam⁻¹ ≤ f.old x) ∧
      ∀ i x, x ∈ P.patch i →
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential D o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.old x) (Ici 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential E o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.new x) (Ici 0) 0 := by
  obtain ⟨f,hFloor,_,hTrace⟩ := r42_actual_far_atlas_flux_with_domination_oriented hD hUpper hLower o
    ht hlam hOld hNew hpD P hpAway hM hBulk hOuter
  exact ⟨f,hFloor,hTrace⟩

/-- The axial specialization of the oriented estimate. -/
theorem r42_actual_far_atlas_flux_with_domination
    {D E : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    (hpD : pole (1/8) ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) (pole (1/8))
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x)
    {K : Set Space}
    (hOuter : ∀ i x, x ∈ P.patch i → x ∉ K →
      affineFaceNormal (P.frame i) = r42Normal ∧ planarHeight (o+t • x) = 0) :
    ∃ f : R42FarFlux P.area
        ((harmonicMeasure (r42PostSiteDomain D o t) (pole (1/8))).restrict P.region),
      (∀ᵐ x ∂P.area, x ∉ K → lam⁻¹ ≤ f.old x) ∧
      (∀ᵐ x ∂P.area, f.green x ≤ 2^16*f.old x) ∧
      ∀ i x, x ∈ P.patch i →
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential D o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.old x) (Ici 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential E o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.new x) (Ici 0) 0 := by
  exact r42_actual_far_atlas_flux_with_domination_oriented hD hUpper hLower o ht hlam
    hOld hNew hpD P P.pole_away hM hBulk hOuter

/-- The axial specialization of the oriented estimate. -/
theorem r42_actual_far_atlas_flux
    {D E : Set Space} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hOld : SiteHarmonicData (r42PostSiteDomain D o t) (r42PostSitePotential D o t lam))
    (hNew : SiteHarmonicData (r42PostSiteDomain E o t) (r42PostSitePotential E o t lam))
    (hpD : pole (1/8) ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hBulk : ∀ x ∈ r42PostSiteDomain D o t, (42/100:ℝ) < ‖x‖ →
      let U := r42PostSitePotential D o t lam
      let V := r42PostSitePotential E o t lam
      let G := brownianGreen3 (r42PostSiteDomain D o t) (pole (1/8))
      U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x)
    {K : Set Space}
    (hOuter : ∀ i x, x ∈ P.patch i → x ∉ K →
      affineFaceNormal (P.frame i) = r42Normal ∧ planarHeight (o+t • x) = 0) :
    ∃ f : R42FarFlux P.area
        ((harmonicMeasure (r42PostSiteDomain D o t) (pole (1/8))).restrict P.region),
      (∀ᵐ x ∂P.area, x ∉ K → lam⁻¹ ≤ f.old x) ∧
      ∀ i x, x ∈ P.patch i →
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential D o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.old x) (Ici 0) 0 ∧
        HasDerivWithinAt (fun s : ℝ ↦ r42PostSitePotential E o t lam
          (x+s • affineFaceNormal (P.frame i))) (f.new x) (Ici 0) 0 := by
  exact r42_actual_far_atlas_flux_oriented hD hUpper hLower o ht hlam
    hOld hNew hpD P P.pole_away hM hBulk hOuter

#print axioms r42_actual_far_atlas_flux_with_domination
#print axioms r42_actual_far_atlas_flux

#print axioms r42_actual_far_atlas_flux_with_domination_oriented
#print axioms r42_actual_far_atlas_flux_oriented

end

end ABG4.Periodic
