module

public import ABG4.ActualSerialStageDensity
public import ABG4.RellichR42FarAtlasCover
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! The far atlas for actual nested serial stages, with their common orientation and seam null sets. -/

@[expose] public section
namespace ABG4.ActualSerialFarAtlas

open ABG4.Periodic ABG4.Rellich ActualSerialStageDensity ActualStageEntropyBalance
open Filter Harmonic MeasureTheory Metric MixedHighStageTraceGeometry MixedPhaseGeometry
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal InnerProductSpace MeasureTheory RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- Inclusion of two centered local halfspaces forces equality of inward unit normals. -/
theorem inward_normal_eq_of_local_subset {A E : Set (Ambient 3)} (hAE : A ⊆ E)
    {z u v : Ambient 3} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hA : ∀ x ∈ ball z r, x ∈ A ↔ 0 < ⟪x-z,u⟫_ℝ)
    (hE : ∀ x ∈ ball z r, x ∈ E ↔ 0 < ⟪x-z,v⟫_ℝ) : u = v := by
  by_contra hne
  have hn : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hU : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hV : ⟪v,v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hs : 0 < ⟪u-v,u-v⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hc : ⟪v,u⟫_ℝ = ⟪u,v⟫_ℝ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, hU, hV, hc] at hs
  have h₁ : 0 < ⟪u-v,u⟫_ℝ := by
    rw [inner_sub_left, hU, hc]
    linarith only [hs]
  have h₂ : ⟪u-v,v⟫_ℝ ≤ 0 := by
    rw [inner_sub_left, hV]
    linarith only [hs]
  let a := (r/2)/‖u-v‖
  have ha : 0 < a := div_pos (by positivity) hn
  let x := z + a • (u-v)
  have hvec : x-z = a • (u-v) := by simp [x]
  have hx : x ∈ ball z r := by
    rw [mem_ball,dist_eq_norm,hvec,norm_smul,Real.norm_of_nonneg ha.le,
      div_mul_cancel₀ _ hn.ne']
    linarith only [hr]
  have hxA : x ∈ A := (hA x hx).2 (by rw [hvec, real_inner_smul_left]; exact mul_pos ha h₁)
  have hxE := (hE x hx).1 (hAE hxA)
  rw [hvec, real_inner_smul_left] at hxE
  exact hxE.not_ge (mul_nonpos_of_nonneg_of_nonpos ha.le h₂)

/-- Both physical stages have the same inward-oriented chart at every shared regular point. -/
theorem serial_shared_affineFace (B : GeneratorBounds t) {n m : ℕ} (hnm : n ≤ m)
    {z : Ambient 3} (hn : z ∈ frontier (stage B 1 n)) (hm : z ∈ frontier (stage B 1 m))
    (hnS : z ∉ finiteStageSeams B 1 n) (hmS : z ∉ finiteStageSeams B 1 m) :
    ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (r : ℝ), 0 < r ∧ ∀ x ∈ ball z r,
      (x ∈ stage B 1 n ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) ∧
      (x ∈ stage B 1 m ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) := by
  obtain ⟨a,L,ha,hL⟩ := affineFaceAt_stage_off_seams B 1 n hn hnS
  obtain ⟨b,K,hb,hK⟩ := affineFaceAt_stage_off_seams B 1 m hm hmS
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hOld (x) (hx : x ∈ ball z r) := hL x (ball_subset_ball (min_le_left a b) hx)
  have hNew (x) (hx : x ∈ ball z r) := hK x (ball_subset_ball (min_le_right a b) hx)
  have hNormal := inward_normal_eq_of_local_subset
    (fluidStage_monotone 1 (positiveProfile B) (tree t 1).site hnm) hr
    (norm_affineFaceNormal L) (norm_affineFaceNormal K) hOld hNew
  exact ⟨L,r,hr,fun x hx => ⟨hOld x hx, hNormal.symm ▸ hNew x hx⟩⟩

private theorem isClosed_stageSeams (B : GeneratorBounds t) (n : ℕ) :
    IsClosed (finiteStageSeams B 1 n) := by
  apply isClosed_iUnion_of_finite
  intro j
  let a := (tree t 1).site j
  apply a.placement.chart.isClosedMap
  apply isClosed_iUnion_of_finite
  intro i
  let S := capProfilePhysicalSeam (profileAt 1 (positiveProfile B) a.generation) i
  change IsClosed ((fun x : Ambient 3 => x - S.base) ⁻¹' (S.direction : Set (Ambient 3)))
  exact S.direction.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

/-- Two-dimensional Euclidean Hausdorff measure vanishes on affine line covers. -/
theorem euclideanHausdorff_null_of_lineCover {S : Set (Ambient 3)} (hS : CountableLineCover S) :
    (μHE[2] : Measure (Ambient 3)) S = 0 := by
  have hLine (a b : Ambient 3) : (μHE[2] : Measure (Ambient 3)) (seamLine a b) = 0 := by
    let f : ℝ → Ambient 3 := fun s => s • (b-a)+a
    have hf : Differentiable ℝ f := by
      dsimp [f]
      fun_prop
    have hZero : (μH[2] : Measure ℝ) = 0 := Real.hausdorffMeasure_of_finrank_lt (by simp)
    have hIm := hf.differentiableOn.hausdorffMeasure_image_eq_zero (by norm_num : (0:ℝ) ≤ 2)
      (show (μH[2] : Measure ℝ) univ = 0 by simp [hZero])
    rw [image_univ] at hIm
    have hLineEq : seamLine a b = range f := by
      unfold seamLine
      congr 1
    rw [hLineEq, Measure.euclideanHausdorffMeasure_def, smul_apply]
    simp only [Nat.cast_ofNat, hIm, smul_zero]
  obtain ⟨L,hL,hCov⟩ := hS
  apply measure_mono_null hCov
  let _ := hL.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun p => hLine p.val.1 p.val.2

/-- The translation and positive dilation used in the R42 site normalization. -/
def siteMap (o : Ambient 3) (w : ℝ) (hw : 0 < w) : Ambient 3 ≃ₜ Ambient 3 :=
  exitSimilarity o hw (LinearIsometryEquiv.refl ℝ (Ambient 3))

@[simp] theorem siteMap_apply (o : Ambient 3) (w : ℝ) (hw : 0 < w) (x : Ambient 3) :
    siteMap o w hw x = o + w • x := rfl

private theorem siteMap_dist (o : Ambient 3) (w : ℝ) (hw : 0 < w) (x y : Ambient 3) :
    dist (siteMap o w hw x) (siteMap o w hw y) = w * dist x y := by
  rw [siteMap_apply,siteMap_apply,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg hw.le,← dist_eq_norm]

private theorem siteMap_preimageSeams_lineCover {S : Set (Ambient 3)} (hS : CountableLineCover S)
    (o : Ambient 3) (w : ℝ) (hw : 0 < w) : CountableLineCover (siteMap o w hw ⁻¹' S) := by
  let G : Ambient 3 →ᵃ[ℝ] Ambient 3 :=
    (w⁻¹ • (LinearMap.id : Ambient 3 →ₗ[ℝ] Ambient 3)).toAffineMap -
      AffineMap.const ℝ (Ambient 3) (w⁻¹ • o)
  have hG (x : Ambient 3) : siteMap o w hw (G x) = x := by
    change o + w • (w⁻¹ • x - w⁻¹ • o) = x
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hw.ne',one_smul,one_smul]
    abel
  have hEq : siteMap o w hw ⁻¹' S = G '' S := by
    ext x
    constructor
    · intro hx
      refine ⟨siteMap o w hw x, hx, (siteMap o w hw).injective (hG _)⟩
    · rintro ⟨y,hy,rfl⟩
      change siteMap o w hw (G y) ∈ S
      rwa [hG]
  exact hEq ▸ hS.image G

/-- The full shared frontier outside the far radius, in the normalized coordinates of the site. -/
def farShared (B : GeneratorBounds t) (n m : ℕ) (o : Ambient 3) (w : ℝ) : Set (Ambient 3) :=
  (frontier (r42PostSiteDomain (stage B 1 n) o w) ∩ frontier (r42PostSiteDomain (stage B 1 m) o w)) ∩
    {x | (42/100:ℝ) < ‖x‖}

/-- The physical seam lines of both serial stages pulled back to the site chart. -/
def normalizedSeams (B : GeneratorBounds t) (n m : ℕ) (o : Ambient 3) (w : ℝ)
    (hw : 0 < w) : Set (Ambient 3) :=
  siteMap o w hw ⁻¹' (finiteStageSeams B 1 n ∪ finiteStageSeams B 1 m)

theorem measurableSet_farShared (B : GeneratorBounds t) (n m : ℕ) (o : Ambient 3) (w : ℝ) :
    MeasurableSet (farShared B n m o w) :=
  (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).inter
    (isOpen_lt continuous_const continuous_norm).measurableSet

theorem normalizedSeams_null (B : GeneratorBounds t) (n m : ℕ) (o : Ambient 3) (w : ℝ)
    (hw : 0 < w) : (μHE[2] : Measure (Ambient 3)) (normalizedSeams B n m o w hw) = 0 :=
  euclideanHausdorff_null_of_lineCover (siteMap_preimageSeams_lineCover
    ((finiteStageSeams_lineCover B 1 n).union (finiteStageSeams_lineCover B 1 m)) o w hw)

private theorem normalizeHalfspace {D : Set (Ambient 3)} (o : Ambient 3) (w : ℝ) (hw : 0 < w)
    {x : Ambient 3} {R : ℝ} (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (h : ∀ y ∈ ball (siteMap o w hw x) R, y ∈ D ↔ 0 < ⟪y-siteMap o w hw x,affineFaceNormal L⟫_ℝ) :
    ∀ y ∈ ball x (R/w), y ∈ r42PostSiteDomain D o w ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ := by
  intro y hy
  have hBall : siteMap o w hw y ∈ ball (siteMap o w hw x) R := by
    rw [mem_ball,siteMap_dist]
    exact mul_comm w (dist y x) ▸ (lt_div_iff₀ hw).1 (mem_ball.mp hy)
  change siteMap o w hw y ∈ D ↔ _
  rw [h _ hBall,siteMap_apply,siteMap_apply,add_sub_add_left_eq_sub,← smul_sub,real_inner_smul_left,
    mul_pos_iff_of_pos_left hw]

private theorem stage_outside_aperture_eq_upper (B : GeneratorBounds t) (n : ℕ)
    {x : Ambient 3} (hx : x ∉ openFootprintWindow) : x ∈ stage B 1 n ↔ x ∈ upperHalfSpace 2 := by
  change x ∈ upperHalfSpace 2 ∪ graftStage 1 (positiveProfile B) (tree t 1).site n ↔ _
  have hSub := graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n
  exact ⟨fun h => h.elim id (fun hG => (hx (horizontalPyramid_subset_openFootprintWindow (hSub hG))).elim),
    Or.inl⟩

private theorem frontier_postSiteDomain (D : Set (Ambient 3)) (o : Ambient 3) (w : ℝ)
    (hw : 0 < w) : frontier (r42PostSiteDomain D o w) = siteMap o w hw ⁻¹' frontier D :=
  ((siteMap o w hw).preimage_frontier D).symm

private theorem physical_exterior_witness (B : GeneratorBounds t) (n m : ℕ)
    (o : Ambient 3) (w : ℝ) (hw : 0 < w) :
    ∃ x ∈ farShared B n m o w,
      ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (R : ℝ), 0 < R ∧ ∀ y ∈ ball x R,
        (y ∈ r42PostSiteDomain (stage B 1 n) o w ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ) ∧
        (y ∈ r42PostSiteDomain (stage B 1 m) o w ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ) := by
  let F := siteMap o w hw
  let a := |o.ofLp 0| + w + 2
  let p : Ambient 2 := WithLp.toLp 2 fun _ => a
  let z := planeEmbed p
  let x := F.symm z
  have hx : F x = z := F.apply_symm_apply z
  have hz₀ : z.ofLp (0 : Fin 3) = a := rfl
  have hz₂ : z.ofLp (2 : Fin 3) = 0 := FlatRate.planeEmbed_height p
  have ha : 1/2 < a := by dsimp [a]; linarith only [abs_nonneg (o.ofLp 0), hw]
  have hOut (y : Ambient 3) (hy : 1/2 < y.ofLp (0 : Fin 3)) : y ∉ openFootprintWindow := by
    intro h
    have h' : |y.ofLp (0 : Fin 3)| < 1/2 := h (0 : Fin 2)
    exact hy.not_ge ((le_abs_self _).trans h'.le)
  have hzFront (j : ℕ) : z ∈ frontier (stage B 1 j) := by
    have h : z ∈ range (@planeEmbed 2) ∩ openFootprintWindowᶜ :=
      ⟨⟨p,rfl⟩, hOut z (hz₀ ▸ ha)⟩
    rw [← frontier_outside_aperture B j] at h
    exact h.1
  have hEq₀ : o.ofLp (0 : Fin 3) + w * x.ofLp (0 : Fin 3) = a :=
    (congrArg (fun v : Ambient 3 => v.ofLp (0 : Fin 3)) hx).trans hz₀
  have hFar : (42/100:ℝ) < ‖x‖ := by
    have hOne : 1 < x.ofLp (0 : Fin 3) := by
      apply (mul_lt_mul_iff_right₀ hw).mp
      rw [mul_one,mul_comm]
      dsimp [a] at hEq₀
      linarith only [hEq₀, le_abs_self (o.ofLp 0)]
    exact (by norm_num : (42/100:ℝ) < 1).trans
      (hOne.trans_le ((le_abs_self _).trans (PiLp.norm_apply_le x (0 : Fin 3))))
  have hFront (j : ℕ) : x ∈ frontier (r42PostSiteDomain (stage B 1 j) o w) := by
    rw [frontier_postSiteDomain _ _ _ hw]
    change F x ∈ frontier (stage B 1 j)
    rw [hx]
    exact hzFront j
  let U := {y : Ambient 3 | (1/2:ℝ) < (F y).ofLp 0}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp F.continuous)
  have hxU : x ∈ U := by change (1/2:ℝ) < (F x).ofLp 0; rwa [hx,hz₀]
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hU x hxU
  let L := LinearIsometryEquiv.refl ℝ (Ambient 3)
  have hNormal : affineFaceNormal L = r42Normal := rfl
  refine ⟨x, ⟨⟨hFront n,hFront m⟩,hFar⟩,L,R,hR,fun y hy => ?_⟩
  have hLocal (j : ℕ) : y ∈ r42PostSiteDomain (stage B 1 j) o w ↔
      0 < ⟪y-x,affineFaceNormal L⟫_ℝ := by
    change F y ∈ stage B 1 j ↔ _
    rw [stage_outside_aperture_eq_upper B j (hOut _ (hBall hy)),hNormal,real_inner_comm,
      r42Normal,EuclideanSpace.basisFun_inner]
    change 0 < (F y).ofLp (2 : Fin 3) ↔ 0 < (y-x).ofLp (2 : Fin 3)
    have hDiff : (F y).ofLp (2 : Fin 3) = w * (y-x).ofLp (2 : Fin 3) := by
      have hp : (F x).ofLp (2 : Fin 3) = 0 := hx ▸ hz₂
      change o.ofLp (2 : Fin 3) + w * x.ofLp (2 : Fin 3) = 0 at hp
      change o.ofLp (2 : Fin 3) + w * y.ofLp (2 : Fin 3) =
        w * (y.ofLp (2 : Fin 3)-x.ofLp (2 : Fin 3))
      linarith only [hp]
    rw [hDiff,mul_pos_iff_of_pos_left hw]
  exact ⟨hLocal n,hLocal m⟩

private theorem exists_atlas_of_measurable_shared {A E S : Set (Ambient 3)}
    (hA : IsOpen A) (hS : MeasurableSet S) (hFront : S ⊆ frontier A)
    (hFar : ∀ x ∈ S, (42/100:ℝ) < ‖x‖)
    (hLocal : ∀ x ∈ S, ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (R : ℝ), 0 < R ∧
      ∀ y ∈ ball x R, (y ∈ A ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ) ∧
        (y ∈ E ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ))
    {z : Ambient 3} (hz : z ∈ frontier A) (hzFar : (42/100:ℝ) < ‖z‖)
    (hzLocal : ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (R : ℝ), 0 < R ∧
      ∀ y ∈ ball z R, (y ∈ A ↔ 0 < ⟪y-z,affineFaceNormal L⟫_ℝ) ∧
        (y ∈ E ↔ 0 < ⟪y-z,affineFaceNormal L⟫_ℝ)) :
    ∃ P : R42FarAtlas A E, P.region = S := by
  classical
  by_cases hNE : S.Nonempty
  · exact r42_far_atlas_exists_of_local_shared_faces hA hS hNE hFront hFar hLocal
  · rw [Set.not_nonempty_iff_eq_empty] at hNE
    subst S
    obtain ⟨P,_⟩ := r42_far_atlas_exists_of_local_shared_faces hA (measurableSet_singleton z)
      (Set.singleton_nonempty z) (Set.singleton_subset_iff.mpr hz)
      (by intro x hx; simpa only [Set.mem_singleton_iff.mp hx] using hzFar)
      (by intro x hx; simpa only [Set.mem_singleton_iff.mp hx] using hzLocal)
    refine ⟨{P with
      patch := fun _ => ∅
      measurable_patch := fun _ => MeasurableSet.empty
      disjoint_patch := fun _ _ _ => by simp
      patch_geometry := fun _ _ hx => hx.elim}, ?_⟩
    change (⋃ _ : ℕ, (∅ : Set (Ambient 3))) = ∅
    exact iUnion_empty

/-- Actual nested serial stages admit an exact shared-far atlas after deleting both seam lists.
Its area agrees with the full shared-far Hausdorff measure, and the deleted physical set has
zero entrance flux at both stages. -/
theorem actual_r42_far_atlas (B : GeneratorBounds t) {n m : ℕ} (hnm : n ≤ m)
    (o : Ambient 3) (w : ℝ) (hw : 0 < w) :
    ∃ P : R42FarAtlas (r42PostSiteDomain (stage B 1 n) o w) (r42PostSiteDomain (stage B 1 m) o w),
      P.region = farShared B n m o w \ normalizedSeams B n m o w hw ∧
      P.area = (μHE[2] : Measure (Ambient 3)).restrict (farShared B n m o w) ∧
      (μHE[2] : Measure (Ambient 3)) (farShared B n m o w \ P.region) = 0 ∧
      siteFlux B n (siteMap o w hw '' (farShared B n m o w \ P.region)) = 0 ∧
      siteFlux B m (siteMap o w hw '' (farShared B n m o w \ P.region)) = 0 := by
  let S := farShared B n m o w
  let Z := normalizedSeams B n m o w hw
  let F := siteMap o w hw
  let A := r42PostSiteDomain (stage B 1 n) o w
  let E := r42PostSiteDomain (stage B 1 m) o w
  let μ : Measure (Ambient 3) := μHE[2]
  have hA : IsOpen A := r42PostSiteDomain_isOpen (site_open B n) o w
  have hZ : MeasurableSet Z :=
    ((isClosed_stageSeams B n).union (isClosed_stageSeams B m)).measurableSet.preimage F.continuous.measurable
  have hM : MeasurableSet (S \ Z) := (measurableSet_farShared B n m o w).diff hZ
  have hLocal (x : Ambient 3) (hx : x ∈ S \ Z) :
      ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (R : ℝ), 0 < R ∧ ∀ y ∈ ball x R,
        (y ∈ A ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ) ∧ (y ∈ E ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ) := by
    have hxA : x ∈ frontier A := hx.1.1.1
    have hxE : x ∈ frontier E := hx.1.1.2
    change x ∈ frontier (r42PostSiteDomain (stage B 1 n) o w) at hxA
    change x ∈ frontier (r42PostSiteDomain (stage B 1 m) o w) at hxE
    rw [frontier_postSiteDomain _ _ _ hw] at hxA hxE
    have hN : F x ∉ finiteStageSeams B 1 n := fun h => hx.2 (Or.inl h)
    have hE : F x ∉ finiteStageSeams B 1 m := fun h => hx.2 (Or.inr h)
    obtain ⟨L,R,hR,hPair⟩ := serial_shared_affineFace B hnm hxA hxE hN hE
    refine ⟨L,R/w,div_pos hR hw,fun y hy => ⟨?_,?_⟩⟩
    · exact normalizeHalfspace o w hw L (fun _ hy' => (hPair _ hy').1) y hy
    · exact normalizeHalfspace o w hw L (fun _ hy' => (hPair _ hy').2) y hy
  obtain ⟨z,hz,hzLocal⟩ := physical_exterior_witness B n m o w hw
  obtain ⟨P,hRegion⟩ := exists_atlas_of_measurable_shared hA hM
    (fun _ hx => hx.1.1.1) (fun _ hx => hx.1.2) hLocal hz.1.1 hz.2 hzLocal
  have hNull : μ Z = 0 := normalizedSeams_null B n m o w hw
  have hRemoved : S \ P.region ⊆ Z := by
    intro x hx
    by_contra h
    exact hx.2 (hRegion.symm ▸ ⟨hx.1,h⟩)
  have hAE : P.region =ᵐ[μ] S := by
    have hAvoid : ∀ᵐ x ∂μ, x ∉ Z := ae_iff.mpr (by simpa using hNull)
    filter_upwards [hAvoid] with x hx
    change x ∈ P.region ↔ x ∈ S
    rw [hRegion]
    simp [hx]
  have hArea : P.area = μ.restrict S :=
    (r42_far_atlas_area_eq_euclideanHausdorff P).trans (Measure.restrict_congr_set hAE)
  have hPhys : F '' (S \ P.region) ⊆ finiteStageSeams B 1 n ∪ finiteStageSeams B 1 m := by
    rintro _ ⟨x,hx,rfl⟩
    exact hRemoved hx
  have hFlux (j : ℕ) : siteFlux B j (F '' (S \ P.region)) = 0 := by
    have hNull' : μ (F '' (S \ P.region)) = 0 := measure_mono_null hPhys
      (euclideanHausdorff_null_of_lineCover
        ((finiteStageSeams_lineCover B 1 n).union (finiteStageSeams_lineCover B 1 m)))
    exact siteFlux_absolutelyContinuous B j ((Measure.restrict_le_self _).trans_eq hNull' |>.antisymm zero_le)
  exact ⟨P,hRegion,hArea,measure_mono_null hRemoved hNull,hFlux n,hFlux m⟩

/-- The far atlas at the actual center and octadic width of the next serial site. -/
theorem actual_site_r42_far_atlas (B : GeneratorBounds t) (n : ℕ) :
    let a := (tree t 1).site n
    let o := a.placement.center
    let w := octadicScale a.placement.exponent
    let hw := octadicScale_pos a.placement.exponent
    ∃ P : R42FarAtlas (r42PostSiteDomain (stage B 1 n) o w)
        (r42PostSiteDomain (stage B 1 (n+1)) o w),
      P.region = farShared B n (n+1) o w \ normalizedSeams B n (n+1) o w hw ∧
      P.area = (μHE[2] : Measure (Ambient 3)).restrict (farShared B n (n+1) o w) ∧
      (μHE[2] : Measure (Ambient 3)) (farShared B n (n+1) o w \ P.region) = 0 ∧
      siteFlux B n (siteMap o w hw '' (farShared B n (n+1) o w \ P.region)) = 0 ∧
      siteFlux B (n+1) (siteMap o w hw '' (farShared B n (n+1) o w \ P.region)) = 0 := by
  intro a o w hw
  exact actual_r42_far_atlas B (Nat.le_succ n) o w hw

end
end ABG4.ActualSerialFarAtlas
