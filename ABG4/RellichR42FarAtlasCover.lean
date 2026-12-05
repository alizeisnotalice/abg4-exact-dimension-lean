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
theorem r42_far_atlas_exists_of_local_shared_faces {A E S : Set Space}
    (hA : IsOpen A) (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (hFront : S ⊆ frontier A) (hFar : ∀ x ∈ S, (42/100:ℝ) < ‖x‖)
    (hFace : ∀ x ∈ S, ∃ (L : Space ≃ₗᵢ[ℝ] Space) (R : ℝ), 0 < R ∧
      ∀ z ∈ ball x R,
        (z ∈ A ↔ 0 < inner ℝ (z-x) (affineFaceNormal L)) ∧
        (z ∈ E ↔ 0 < inner ℝ (z-x) (affineFaceNormal L))) :
    ∃ P : R42FarAtlas A E, P.region = S := by
  classical
  let I := {x : Space // x ∈ S}
  let : Nonempty I := ⟨⟨hNonempty.choose,hNonempty.choose_spec⟩⟩
  choose L R hR hChart using fun x : I ↦ hFace x.val x.property
  have hpole : ‖pole (1/8)‖ = (1/8:ℝ) := by
    rw [pole, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  let r (x : I) : ℝ := min (R x) (dist (pole (1/8)) x.val/2)
  have hr (x : I) : 0 < r x := by
    refine lt_min (hR x) (div_pos (dist_pos.mpr (fun h ↦ ?_)) (by norm_num))
    have ht := hFar x.val x.property
    rw [← h, hpole] at ht
    norm_num at ht
  let V (x : I) := ball x.val (r x/4)
  have hCover : S ⊆ ⋃ i : I, V i := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by have := hr ⟨x,hx⟩; positivity)⟩
  obtain ⟨f,hCount⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover V
    (fun _ ↦ isOpen_ball) hCover
  let U (i : ℕ) := S ∩ V (f i)
  have hU : ∀ i, MeasurableSet (U i) := fun _ ↦ hS.inter isOpen_ball.measurableSet
  refine ⟨⟨disjointed U,fun i ↦ (f i).val,fun i ↦ L (f i),fun i ↦ r (f i),
    MeasurableSet.disjointed hU,disjoint_disjointed U,fun i ↦ hr (f i),?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    have hd := mem_ball.mp hi
    have hh : r (f i) ≤ dist (pole (1/8)) (f i).val/2 := min_le_right _ _
    linarith only [hd,hh,dist_nonneg (x := pole (1/8)) (y := (f i).val)]
  · intro i x hx
    have h := disjointed_subset U i hx
    have hV : x ∈ ball (f i).val (r (f i)/4) := h.2
    have hSmall : ball (f i).val (r (f i)/4) ⊆ ball (f i).val (R (f i)) :=
      ball_subset_ball (by linarith only [min_le_left (R (f i)) (dist (pole (1/8)) (f i).val/2), hr (f i)])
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

#print axioms r42_far_atlas_exists_of_local_shared_faces

end

end ABG4.Periodic
