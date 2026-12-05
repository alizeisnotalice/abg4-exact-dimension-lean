module

public import ABG4.ActualSerialFarAtlas
import Mathlib.Tactic

/-! The compact exceptional region for the old flux floor in the actual far atlas. -/

@[expose] public section
namespace ABG4.ActualSerialFarAtlas

open ABG4.Periodic ActualSerialStageDensity ActualStageEntropyBalance
open Harmonic MeasureTheory Metric MixedPhaseGeometry OrganizedSites PhysicalMixedLayout
open PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal InnerProductSpace MeasureTheory RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem horizontalPyramid_subset_closedBall :
    horizontalPyramid ⊆ closedBall (0 : Ambient 3) 1 := by
  intro x hx
  have h₀ := hx (0 : Fin 2)
  have h₁ := hx (1 : Fin 2)
  change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp 0|) at h₀
  change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp 1|) at h₁
  have hCoord (j : Fin 3) : |x.ofLp j| ≤ 1/2 := by
    fin_cases j
    · change |x.ofLp 0| ≤ 1/2
      linarith only [h₀, abs_nonneg (x.ofLp 2)]
    · change |x.ofLp 1| ≤ 1/2
      linarith only [h₁, abs_nonneg (x.ofLp 2)]
    · change |x.ofLp 2| ≤ 1/2
      linarith only [h₀, abs_nonneg (x.ofLp 0)]
  rw [mem_closedBall,dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  have hSq (j : Fin 3) : ‖x.ofLp j‖^2 ≤ (1/2:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord j) 2
  linarith only [hSq 0,hSq 1,hSq 2]

private theorem stage_outside_support_eq_upper (B : GeneratorBounds t) (n : ℕ)
    {x : Ambient 3} (hx : x ∉ closedBall 0 1) : x ∈ stage B 1 n ↔ x ∈ upperHalfSpace 2 := by
  change x ∈ upperHalfSpace 2 ∪ graftStage 1 (positiveProfile B) (tree t 1).site n ↔ _
  have hSub := graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n
  exact ⟨fun h => h.elim id (fun hG => (hx (horizontalPyramid_subset_closedBall (hSub hG))).elim),
    Or.inl⟩

/-- The normalized preimage of a single compact support ball for every physical stage. -/
def oldFloorExceptional (o : Ambient 3) (w : ℝ) (hw : 0 < w) : Set (Ambient 3) :=
  siteMap o w hw ⁻¹' closedBall 0 1

theorem isCompact_oldFloorExceptional (o : Ambient 3) (w : ℝ) (hw : 0 < w) :
    IsCompact (oldFloorExceptional o w hw) := (siteMap o w hw).isCompact_preimage.2 (isCompact_closedBall _ _)

/-- Hausdorff area scales by the inverse square under the site coordinate map. -/
theorem euclideanArea_preimage_siteMap (o : Ambient 3) (w : ℝ) (hw : 0 < w)
    (S : Set (Ambient 3)) : (μHE[2] : Measure (Ambient 3)) (siteMap o w hw ⁻¹' S) =
      ‖w‖₊⁻¹ ^ (2 : ℕ) • (μHE[2] : Measure (Ambient 3)) S := by
  let T : Ambient 3 → Ambient 3 := fun x => o + x
  have hT : Isometry T := Isometry.of_dist_eq fun x y => by simp [T,dist_eq_norm]
  have hRange : range T = univ := Set.range_eq_univ.mpr fun x => ⟨x-o, by simp [T]⟩
  have h := euclideanHausdorffMeasure_homothety_preimage 2 (0 : Ambient 3) hw.ne' (T ⁻¹' S)
  have hTrans := hT.euclideanHausdorffMeasure_preimage (d := 2) S
  rw [hRange,inter_univ] at hTrans
  rw [hTrans] at h
  simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    preimage_preimage] at h
  have hEq : (fun x : Ambient 3 => T (w • x)) = siteMap o w hw :=
    funext fun x => (siteMap_apply o w hw x).symm
  rwa [hEq] at h

/-- The old-density exceptional set is compact and has finite true area for the actual atlas. -/
theorem actual_r42_far_atlas_finite_exceptional (B : GeneratorBounds t) (n m : ℕ)
    (o : Ambient 3) (w : ℝ) (hw : 0 < w)
    (P : R42FarAtlas (r42PostSiteDomain (stage B 1 n) o w) (r42PostSiteDomain (stage B 1 m) o w))
    (hP : P.region ⊆ farShared B n m o w) : P.area (oldFloorExceptional o w hw) < ⊤ := by
  let C := closedBall (0 : Ambient 3) 1
  let F := siteMap o w hw
  let D := stage B 1 n
  let H : Measure (Ambient 3) := μHE[2]
  have hF (x : Ambient 3) (hx : x ∈ P.region) : F x ∈ frontier D := by
    have h := (hP hx).1.1
    change x ∈ frontier (F ⁻¹' D) at h
    rw [← F.preimage_frontier] at h
    exact h
  have hK : IsCompact (oldFloorExceptional o w hw) := isCompact_oldFloorExceptional o w hw
  have hPhysical : H (C ∩ frontier D) < ⊤ := by
    have hFin : siteArea B n C < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    rwa [siteArea,Measure.restrict_apply isClosed_closedBall.measurableSet] at hFin
  have hClip : oldFloorExceptional o w hw ∩ P.region ⊆ F ⁻¹' (C ∩ frontier D) :=
    fun _ hx => ⟨hx.1,hF _ hx.2⟩
  rw [r42_far_atlas_area_eq_euclideanHausdorff,Measure.restrict_apply hK.measurableSet]
  refine (measure_mono hClip).trans_lt ?_
  change H (siteMap o w hw ⁻¹' (C ∩ frontier D)) < ⊤
  show (μHE[2] : Measure (Ambient 3)) _ < _
  rw [euclideanArea_preimage_siteMap]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hPhysical

private theorem physical_height_zero_off_support (B : GeneratorBounds t) (n : ℕ)
    {z : Ambient 3} (hz : z ∈ frontier (stage B 1 n)) (hOut : z ∉ closedBall 0 1) :
    planarHeight z = 0 := by
  let V := (closedBall (0 : Ambient 3) 1)ᶜ
  have hV : IsOpen V := isClosed_closedBall.isOpen_compl
  have hzFront : z ∈ frontier (stage B 1 n ∩ V) := by
    have h : z ∈ frontier (stage B 1 n) ∩ V := ⟨hz,hOut⟩
    rw [← frontier_inter_open_inter hV] at h
    exact h.1
  have hSub : stage B 1 n ∩ V ⊆ {z : Ambient 3 | 0 ≤ planarHeight z} := fun _ h =>
    (show 0 < planarHeight _ from (stage_outside_support_eq_upper B n h.2).1 h.1).le
  have hClosed : IsClosed {z : Ambient 3 | 0 ≤ planarHeight z} :=
    isClosed_le continuous_const continuous_planarHeight
  exact le_antisymm (le_of_not_gt fun h => hz.2 ((site_open B n).interior_eq.symm ▸ Or.inl h))
    (closure_minimal hSub hClosed hzFront.1)

/-- Outside the compact old-support region the actual old face is the original plane with its
upward unit normal. This is the pointwise geometric hypothesis of the far flux floor. -/
theorem actual_r42_far_atlas_outer_plane (B : GeneratorBounds t) (n m : ℕ)
    (o : Ambient 3) (w : ℝ) (hw : 0 < w)
    (P : R42FarAtlas (r42PostSiteDomain (stage B 1 n) o w) (r42PostSiteDomain (stage B 1 m) o w))
    (hP : P.region ⊆ farShared B n m o w) :
    ∀ i x, x ∈ P.patch i → x ∉ oldFloorExceptional o w hw →
      affineFaceNormal (P.frame i) = r42Normal ∧ planarHeight (o + w • x) = 0 := by
  intro i x hx hOut
  let F := siteMap o w hw
  let D := stage B 1 n
  let A := r42PostSiteDomain D o w
  let c := P.center i
  let L := P.frame i
  have hFront := (hP (mem_iUnion.mpr ⟨i,hx⟩)).1.1
  change x ∈ frontier (F ⁻¹' D) at hFront
  rw [← F.preimage_frontier] at hFront
  have hHeight : planarHeight (F x) = 0 := physical_height_zero_off_support B n hFront hOut
  refine ⟨?_,hHeight⟩
  obtain ⟨hBall,_,hPlate⟩ := P.patch_geometry i x hx
  let V := ball c (P.radius i) ∩ (oldFloorExceptional o w hw)ᶜ
  have hV : IsOpen V := isOpen_ball.inter (isCompact_oldFloorExceptional o w hw).isClosed.isOpen_compl
  have hxV : x ∈ V := ⟨ball_subset_ball (by linarith only [P.pos_radius i]) hBall,hOut⟩
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV x hxV
  have hOld (y : Ambient 3) (hy : y ∈ ball x r) : y ∈ A ↔ 0 < ⟪y-x,affineFaceNormal L⟫_ℝ := by
    have hDiff : y-c = (y-x)+(x-c) := by abel
    rw [P.chart_old i y (hrV hy).1,hDiff,inner_add_left,hPlate,add_zero]
  have hUp (y : Ambient 3) (hy : y ∈ ball x r) : y ∈ A ↔ 0 < ⟪y-x,r42Normal⟫_ℝ := by
    change F y ∈ D ↔ _
    rw [stage_outside_support_eq_upper B n (hrV hy).2,real_inner_comm,r42Normal,EuclideanSpace.basisFun_inner]
    change 0 < planarHeight (F y) ↔ 0 < (y-x).ofLp (2 : Fin 3)
    have hDiff : planarHeight (F y) = w * (y-x).ofLp (2 : Fin 3) := by
      change o.ofLp (2 : Fin 3) + w * x.ofLp (2 : Fin 3) = 0 at hHeight
      change o.ofLp (2 : Fin 3) + w * y.ofLp (2 : Fin 3) =
        w * (y.ofLp (2 : Fin 3)-x.ofLp (2 : Fin 3))
      linarith only [hHeight]
    rw [hDiff,mul_pos_iff_of_pos_left hw]
  exact inward_normal_eq_of_local_subset (Subset.rfl : A ⊆ A) hr
    (norm_affineFaceNormal L) r42Normal_norm hOld hUp

end
end ABG4.ActualSerialFarAtlas
