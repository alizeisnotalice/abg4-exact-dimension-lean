module

public import ABG4.RellichR42FarArea
import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarGreen Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

private theorem r42_far_point_plane_of_shared_chart {D : Set Space} (hD : IsOpen D)
    {c x : Space} {R : ℝ} {L : Space ≃ₗᵢ[ℝ] Space}
    (hx : x ∈ frontier D) (hBall : x ∈ ball c R)
    (hChart : ∀ z ∈ ball c R, z ∈ D ↔ 0 < inner ℝ (z-c) (affineFaceNormal L)) :
    inner ℝ (x-c) (affineFaceNormal L) = 0 := by
  have hxN : x ∉ D := fun h ↦ hx.2 (hD.interior_eq.symm ▸ h)
  have hLe : inner ℝ (x-c) (affineFaceNormal L) ≤ 0 := le_of_not_gt
    (fun h ↦ hxN ((hChart x hBall).2 h))
  have hLocal : x ∈ frontier (D ∩ ball c R) ∩ ball c R := by
    rw [frontier_inter_open_inter isOpen_ball]
    exact ⟨hx,hBall⟩
  have hSubset : D ∩ ball c R ⊆ {z | 0 ≤ inner ℝ (z-c) (affineFaceNormal L)} :=
    fun z hz ↦ ((hChart z hz.2).1 hz.1).le
  have hClosed : IsClosed {z : Space | 0 ≤ inner ℝ (z-c) (affineFaceNormal L)} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  exact hLe.antisymm (closure_minimal hSubset hClosed hLocal.1.1)

/-- Regular shared affine points can be partitioned into disjoint Borel
patches carrying exactly the original physical affine charts. -/
theorem r42_far_atlas_exists_of_local_shared_faces_avoiding {A E S : Set Space}
    (p : Space) (hp : ‖p‖ < (42/100:ℝ))
    (hA : IsOpen A) (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (hFront : S ⊆ frontier A) (hFar : ∀ x ∈ S, (42/100:ℝ) < ‖x‖)
    (hFace : ∀ x ∈ S, ∃ (L : Space ≃ₗᵢ[ℝ] Space) (R : ℝ), 0 < R ∧
      ∀ z ∈ ball x R,
        (z ∈ A ↔ 0 < inner ℝ (z-x) (affineFaceNormal L)) ∧
        (z ∈ E ↔ 0 < inner ℝ (z-x) (affineFaceNormal L))) :
    ∃ P : R42FarAtlas A E, P.region = S ∧ ∀ i, p ∉ ball (P.center i) (P.radius i) := by
  classical
  let I := {x : Space // x ∈ S}
  let : Nonempty I := ⟨⟨hNonempty.choose,hNonempty.choose_spec⟩⟩
  choose L R hR hChart using fun x : I ↦ hFace x.val x.property
  have hpole : ‖pole (1/8)‖ = (1/8:ℝ) := by
    rw [pole, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  let r (x : I) : ℝ := min (R x) (min (dist (pole (1/8)) x.val/2) (dist p x.val/2))
  have hrOld (x : I) : r x ≤ dist (pole (1/8)) x.val/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hrNew (x : I) : r x ≤ dist p x.val/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hr (x : I) : 0 < r x := by
    refine lt_min (hR x) (lt_min ?_ ?_)
    · refine div_pos (dist_pos.mpr (fun h ↦ ?_)) (by norm_num)
      have ht := hFar x.val x.property
      rw [← h, hpole] at ht
      norm_num at ht
    · refine div_pos (dist_pos.mpr (fun h ↦ ?_)) (by norm_num)
      exact (hFar x.val x.property).not_gt (h ▸ hp)
  let V (x : I) := ball x.val (r x/4)
  have hCover : S ⊆ ⋃ i : I, V i := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by have := hr ⟨x,hx⟩; positivity)⟩
  obtain ⟨f,hCount⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover V
    (fun _ ↦ isOpen_ball) hCover
  let U (i : ℕ) := S ∩ V (f i)
  have hU : ∀ i, MeasurableSet (U i) := fun _ ↦ hS.inter isOpen_ball.measurableSet
  refine ⟨⟨disjointed U,fun i ↦ (f i).val,fun i ↦ L (f i),fun i ↦ r (f i),
    MeasurableSet.disjointed hU,disjoint_disjointed U,fun i ↦ hr (f i),?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    have hd := mem_ball.mp hi
    have hh := hrOld (f i)
    linarith only [hd,hh,dist_nonneg (x := pole (1/8)) (y := (f i).val)]
  · intro i x hx
    have h := disjointed_subset U i hx
    have hV : x ∈ ball (f i).val (r (f i)/4) := h.2
    have hSmall : ball (f i).val (r (f i)/4) ⊆ ball (f i).val (R (f i)) :=
      ball_subset_ball (by linarith only [show r (f i) ≤ R (f i) from min_le_left _ _, hr (f i)])
    exact ⟨hV,hFar x h.1,r42_far_point_plane_of_shared_chart hA (hFront h.1) (hSmall hV)
      (fun _ hy ↦ (hChart _ _ hy).1)⟩
  · intro i x hx
    exact (hChart (f i) x ((ball_subset_ball (min_le_left _ _)) hx)).1
  · intro i x hx
    exact (hChart (f i) x ((ball_subset_ball (min_le_left _ _)) hx)).2
  · change (⋃ i, disjointed U i) = S
    rw [iUnion_disjointed]
    exact subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) (fun x hx ↦ by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hCount hx)
      exact mem_iUnion.mpr ⟨i,hx,hi⟩)

  · intro i hi
    have hd := mem_ball.mp hi
    have hh := hrNew (f i)
    linarith only [hd,hh,dist_nonneg (x := p) (y := (f i).val)]

theorem r42_far_atlas_exists_of_local_shared_faces {A E S : Set Space}
    (hA : IsOpen A) (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (hFront : S ⊆ frontier A) (hFar : ∀ x ∈ S, (42/100:ℝ) < ‖x‖)
    (hFace : ∀ x ∈ S, ∃ (L : Space ≃ₗᵢ[ℝ] Space) (R : ℝ), 0 < R ∧
      ∀ z ∈ ball x R,
        (z ∈ A ↔ 0 < inner ℝ (z-x) (affineFaceNormal L)) ∧
        (z ∈ E ↔ 0 < inner ℝ (z-x) (affineFaceNormal L))) :
    ∃ P : R42FarAtlas A E, P.region = S := by
  obtain ⟨P,hEq,_⟩ := r42_far_atlas_exists_of_local_shared_faces_avoiding 0
    (by rw [norm_zero]; norm_num) hA hS hNonempty hFront hFar hFace
  exact ⟨P,hEq⟩

/-- Repartition an existing exact atlas after prescribing the rotated
Brownian pole. The covered boundary and its area are unchanged. -/
theorem R42FarAtlas.exists_avoiding_pole {A E : Set Space} (P : R42FarAtlas A E)
    (hA : IsOpen A) (p : Space) (hpA : p ∈ A) (hp : ‖p‖ < (42/100:ℝ))
    (hFront : P.region ⊆ frontier A) :
    ∃ P' : R42FarAtlas A E, P'.region = P.region ∧ P'.area = P.area ∧
      ∀ i, p ∉ ball (P'.center i) (P'.radius i) := by
  classical
  by_cases hNE : P.region.Nonempty
  · have hLocal (x : Space) (hx : x ∈ P.region) :
        ∃ (L : Space ≃ₗᵢ[ℝ] Space) (R : ℝ), 0 < R ∧
          ∀ y ∈ ball x R,
            (y ∈ A ↔ 0 < inner ℝ (y-x) (affineFaceNormal L)) ∧
            (y ∈ E ↔ 0 < inner ℝ (y-x) (affineFaceNormal L)) := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hBall,_,hPlane⟩ := P.patch_geometry i x hi
      refine ⟨P.frame i,P.radius i/2,by linarith [P.pos_radius i],fun y hy ↦ ?_⟩
      have hY : y ∈ ball (P.center i) (P.radius i) := by
        apply mem_ball.mpr
        have h := dist_triangle y x (P.center i)
        linarith only [h,mem_ball.mp hy,mem_ball.mp hBall,P.pos_radius i]
      have hEQ : inner ℝ (y-P.center i) (affineFaceNormal (P.frame i)) =
          inner ℝ (y-x) (affineFaceNormal (P.frame i)) := by
        rw [show y-P.center i = (y-x)+(x-P.center i) by abel,inner_add_left,hPlane,add_zero]
      rw [← hEQ]
      exact ⟨P.chart_old i y hY,P.chart_new i y hY⟩
    obtain ⟨Q,hQ,hPole⟩ := r42_far_atlas_exists_of_local_shared_faces_avoiding p hp hA
      P.measurable_region hNE hFront (fun x hx ↦ by
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact (P.patch_geometry i x hi).2.1) hLocal
    exact ⟨Q,hQ,by rw [r42_far_atlas_area_eq_euclideanHausdorff Q,hQ,
      r42_far_atlas_area_eq_euclideanHausdorff P],hPole⟩
  · have hP0 : P.region = ∅ := Set.not_nonempty_iff_eq_empty.mp hNE
    let r (i : ℕ) := min (P.radius i) (dist p (P.center i)/2)
    have hNe (i : ℕ) : p ≠ P.center i := by
      intro h
      have hMem : P.center i ∈ A := h ▸ hpA
      have hh := (P.chart_old i _ (mem_ball_self (P.pos_radius i))).1 hMem
      simpa using hh
    have hR (i : ℕ) : 0 < r i :=
      lt_min (P.pos_radius i) (div_pos (dist_pos.mpr (hNe i)) (by norm_num))
    have hSub (i : ℕ) : ball (P.center i) (r i) ⊆ ball (P.center i) (P.radius i) :=
      ball_subset_ball (min_le_left _ _)
    let Q : R42FarAtlas A E := ⟨fun _ ↦ ∅, P.center, P.frame, r,
      fun _ ↦ MeasurableSet.empty,fun _ _ _ ↦ by simp, hR,
      fun i hi ↦ P.pole_away i (hSub i hi), fun _ _ hx ↦ hx.elim,
      fun i x hx ↦ P.chart_old i x (hSub i hx), fun i x hx ↦ P.chart_new i x (hSub i hx)⟩
    have hQ : Q.region = P.region := by rw [hP0]; exact iUnion_empty
    refine ⟨Q,hQ,by rw [r42_far_atlas_area_eq_euclideanHausdorff Q,hQ,
      r42_far_atlas_area_eq_euclideanHausdorff P],fun i hi ↦ ?_⟩
    have hh : r i ≤ dist p (P.center i)/2 := min_le_right _ _
    have hd : dist p (P.center i) < r i := mem_ball.mp hi
    linarith only [hh,hd,dist_nonneg (x := p) (y := P.center i)]

#print axioms R42FarAtlas.exists_avoiding_pole
#print axioms r42_far_atlas_exists_of_local_shared_faces_avoiding
#print axioms r42_far_atlas_exists_of_local_shared_faces

end

end ABG4.Periodic
