module

public import ABG4.RellichR42FarEntropy
public import ABG4.PhysicalMixedHarnack

@[expose] public section
namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.PhysicalCarleson ABG4.PhysicalFarFlux
open ABG4.PhysicalLongLag ABG4.PhysicalMixedHarnack ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.RoundedGenerator ABG4.SixFaces
open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- All finite mixed stages retain the uniform physical slab, globally
defined exterior balls and the continuous outward potential. -/
theorem r42_finite_stage_geometry {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (m : ℕ) :
    let D := stage B p m
    IsOpen D ∧ IsConnected D ∧ upperHalfSpace 2 ⊆ D ∧
      (∀ x ∈ D, -(1/10:ℝ) ≤ planarHeight x) ∧
      Continuous (planarFluxPotential D) ∧
      ∀ z ∈ frontier D, ∀ r > 0, ∃ x y, dist x z = r/4 ∧ dist y z = r/4 ∧
        ball x (r/8) ⊆ D ∩ ball z r ∧ ball y (r/8) ⊆ (closure D)ᶜ ∩ ball z r := by
  let D := stage B p m
  have hD : IsOpen D := fluidStage_open p (positiveProfile B) (tree v p).site m
  have hUpper : upperHalfSpace 2 ⊆ D := subset_union_left
  have hRoot : D ⊆ horizontalRoot (mixedGraft B p) := by
    rw [eventualFluid_eq_union_stages B p]
    exact subset_iUnion (stage B p) m
  have hLower : ∀ x ∈ D, -(1/10:ℝ) ≤ planarHeight x :=
    fun x hx ↦ horizontalRoot_bounded_below (mixedGraft_topology B p).1 x (hRoot hx)
  have hNonempty : D.Nonempty := by
    refine ⟨r42Normal, hUpper ?_⟩
    change 0 < r42Normal (2 : Fin 3)
    simp [r42Normal, EuclideanSpace.basisFun_apply]
  have hConn : IsConnected D :=
    ⟨hNonempty,
      fluidStage_preconnected p (positiveProfile B) (tree v p).site
        (PhysicalStage.FacetIncidence.actual_stage_flat (facetIncidence B p)) m⟩
  have hCork (z : Space) (hz : z ∈ frontier D) (r : ℝ) (hr : 0 < r) :
      ∃ x y, dist x z = r/4 ∧ dist y z = r/4 ∧ ball x (r/8) ⊆ D ∩ ball z r ∧
        ball y (r/8) ⊆ (closure D)ᶜ ∩ ball z r := by
    obtain ⟨M⟩ := actual_finite_bilateral_graph B p m hz hr
    exact M.corkscrews_with_dist hD hz hr
  have hExt : ∀ z ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z' : Space, dist z' z ≤ s ∧ ball z' (a*s) ⊆ Dᶜ := by
    intro z hz
    refine ⟨1/8,1,by norm_num,by norm_num,fun s hs _ ↦ ?_⟩
    obtain ⟨_,y,_,hyd,_,hy⟩ := hCork z hz s hs
    refine ⟨y,hyd.trans_le (by linarith),fun q hq hDq ↦ ?_⟩
    apply (hy _).1 (subset_closure hDq)
    simpa only [div_eq_mul_inv, one_mul, mul_comm s] using hq
  exact ⟨hD,hConn,hUpper,hLower,continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExt,hCork⟩

/-- The actual finite stage supplies each physical shell cone, the
one-scale Harnack bound, and a fixed choice of interior corkscrews. -/
theorem r42_finite_stage_far_cap_geometry {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (m : ℕ) :
    let D := stage B p m
    (∀ z ∈ frontier D, ∀ r > 0, ShellCone D z r) ∧ ComparableScaleBound D ∧
      ∃ pick : Space → ℝ → Space,
        ∀ z ∈ frontier D, ∀ s > 0, InteriorPointAtScale D z s (pick z s) := by
  intro D
  obtain ⟨hD,_,hUpper,hLower,hCont,hCork⟩ := r42_finite_stage_geometry B p m
  have hone : Dᶜ.Nonempty := by
    let x := OrientedFacetWindows.vec 0 0 (-1)
    refine ⟨x, fun hx ↦ ?_⟩
    have h : -(1/10:ℝ) ≤ -1 := hLower _ hx
    norm_num at h
  have hCone (z : Space) (hz : z ∈ frontier D) (r : ℝ) (hr : 0 < r) : ShellCone D z r := by
    obtain ⟨M⟩ := actual_finite_bilateral_graph B p m hz hr
    exact shellCone_of_bilateralGraph hD hz hr M
  refine ⟨hCone, ?_, ?_⟩
  · intro z hz r hr a ha b hb hA hB
    obtain ⟨M⟩ := actual_finite_bilateral_graph B p m hz hr
    exact (profile_comparable_scale_of_bilateral_graph M hD hone hUpper hLower hCont hz hr ha hA hb hB).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 108 ≤ 128))
        (planarFluxPotential_nonneg hD hUpper hLower b))
  · classical
    have hChoose : ∀ z s, ∃ a, (z ∈ frontier D ∧ 0 < s) → InteriorPointAtScale D z s a := by
      intro z s
      by_cases h : z ∈ frontier D ∧ 0 < s
      · obtain ⟨x,_,hxd,_,hx,_⟩ := hCork z h.1 s h.2
        exact ⟨x,fun _ ↦ interiorPointAtScale_of_ball hone h.2 hxd.le (hx.trans inter_subset_left)⟩
      · exact ⟨0, fun h' ↦ (h h').elim⟩
    choose pick hpick using hChoose
    exact ⟨pick,fun z hz s hs ↦ hpick z s ⟨hz,hs⟩⟩

/-- Site normalization of actual exterior corkscrews yields the Newton
approach needed by the old Green stopped representation. -/
theorem r42_finite_stage_oldSite_approach_oriented {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (m : ℕ) (o : Space) {t : ℝ} (ht : 0 < t) (L : Space ≃ₗᵢ[ℝ] Space) :
    ∀ y ∈ frontier (L ⁻¹' r42PostSiteDomain (stage B p m) o t),
      HasExteriorNewtonApproach (L ⁻¹' r42PostSiteDomain (stage B p m) o t) y := by
  let D := stage B p m
  let F := exitSimilarity o ht L
  let A := F ⁻¹' D
  have hDist (x y : Space) : dist (F x) (F y) = t*dist x y := by
    change dist (o+t • L x) (o+t • L y) = _
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm, L.isometry.dist_eq]
  obtain ⟨_,_,_,_,_,hCork⟩ := r42_finite_stage_geometry B p m
  intro y hy
  have hFy : F y ∈ frontier D := by
    change y ∈ F ⁻¹' frontier D
    rw [F.preimage_frontier]
    exact hy
  apply hasExteriorNewtonApproach_of_local_exteriorBalls (a := 1/8) (R := 1) (by norm_num) (by norm_num)
  intro s hs _
  obtain ⟨_,z,_,hZ,_,hBall⟩ := hCork (F y) hFy (t*s) (mul_pos ht hs)
  refine ⟨F.symm z, ?_, ?_⟩
  · have h := hDist (F.symm z) y
    rw [F.apply_symm_apply, hZ] at h
    exact (le_of_mul_le_mul_left (h.symm.trans_le (by linarith only [mul_pos ht hs])) ht)
  · intro x hx hxD
    have hB : F x ∈ ball z (t*s/8) := by
      rw [mem_ball, ← F.apply_symm_apply z, hDist]
      have h := mul_lt_mul_of_pos_left (mem_ball.mp hx) ht
      exact h.trans_eq (by ring)
    exact (hBall hB).1 (subset_closure hxD)

theorem r42_finite_stage_oldSite_approach {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (m : ℕ) (o : Space) {t : ℝ} (ht : 0 < t) :
    ∀ y ∈ frontier (r42PostSiteDomain (stage B p m) o t),
      HasExteriorNewtonApproach (r42PostSiteDomain (stage B p m) o t) y := by
  exact r42_finite_stage_oldSite_approach_oriented B p m o ht (LinearIsometryEquiv.refl ℝ Space)

#print axioms r42_finite_stage_geometry
#print axioms r42_finite_stage_far_cap_geometry
#print axioms r42_finite_stage_oldSite_approach

end

end ABG4.Periodic
