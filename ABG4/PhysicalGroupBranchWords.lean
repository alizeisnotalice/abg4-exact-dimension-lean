module

public import ABG4.PhysicalGroupCoplanar

@[expose] public section
namespace ABG4.PhysicalGroupBranchWords
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces PhysicalGroupCoplanar OrganizedSites

private theorem placement_ext {A B : OctadicPlacement} (hC : A.center = B.center)
    (hF : A.frame = B.frame) (hE : A.exponent = B.exponent) : A = B := by
  cases A
  cases B
  cases hC
  cases hF
  cases hE
  rfl

theorem child_assoc (A B C : OctadicPlacement) :
    (A.child B).child C = A.child (B.child C) := by
  refine placement_ext (OctadicPlacement.child_place A B C.center) ?_ (Nat.add_assoc _ _ _)
  ext x : 1
  rfl

theorem child_unit (A : OctadicPlacement) : A.child OctadicPlacement.unit = A := by
  apply placement_ext
  · change A.place 0 = A.center
    simp [OctadicPlacement.place]
  · ext x : 1
    rfl
  · rfl

theorem unit_child (A : OctadicPlacement) : OctadicPlacement.unit.child A = A := by
  refine placement_ext (OctadicPlacement.unit_chart_apply A.center) ?_ (Nat.zero_add _)
  ext x : 1
  rfl

/-- The unit-scale parent facet chart separates its physical orientation
from each admissible intrinsic Whitney square. -/
noncomputable def facetPlacement (h : NodeIndex → ℝ) (i : FacetIndex) : OctadicPlacement :=
  ⟨frameAt (markedHeight h i) (firstVertex i) 0,frameEquiv (markedHeight h i),0⟩

theorem facetPlacement_child (h : NodeIndex → ℝ) (i : FacetIndex) (q : Square) :
    (facetPlacement h i).child (intrinsicPlacement 0 q) = windowPlacement h i q := by
  have h0 : octadicScale 0 = 1 := by norm_num [octadicScale]
  apply placement_ext
  · change frameAt (markedHeight h i) (firstVertex i) 0 + octadicScale 0 •
      frameEquiv (markedHeight h i) (planeEmbed (squareCenter 0 q)) = _
    rw [h0,one_smul]
    change graphLift (markedHeight h i) (firstVertex i) + frameEquiv (markedHeight h i) 0 +
      frameEquiv (markedHeight h i) (planeEmbed (squareCenter 0 q)) =
      graphLift (markedHeight h i) (firstVertex i) +
      frameEquiv (markedHeight h i) (planeEmbed (squareCenter 0 q))
    rw [map_zero,add_zero]
  · ext x : 1
    rfl
  · exact Nat.zero_add _

def Central (m : Mark) : Prop :=
  ∃ (i : TriangleIndex) (q : Square), m = .inr (.inl i,q)

theorem mark_coplanar_of_not_central (h : NodeIndex → ℝ) (m : Mark) (hm : ¬ Central m) :
    Coplanar (m.placement h) := by
  rcases m with q | ⟨i,q⟩
  · exact coplanar_intrinsic q
  · rcases i with i | i
    · exact (hm ⟨i,q,rfl⟩).elim
    · exact coplanar_ring h i q

theorem wordPlacement_append (h : NodeIndex → ℝ) (u v : Word (count h)) :
    wordPlacement h (u++v) = (wordPlacement h u).child (wordPlacement h v) := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact (child_unit _).symm
  | append_singleton v a ih =>
    rw [← List.append_assoc,wordPlacement_extend,wordPlacement_extend,ih,child_assoc]

theorem wordPlacement_coplanar (h : NodeIndex → ℝ) (s : Word (count h))
    (hs : ∀ a ∈ s, ¬ Central (mark h a)) : Coplanar (wordPlacement h s) := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton s a ih =>
    rw [wordPlacement_extend]
    apply coplanar_child (ih (fun b hb => hs b (by simp [hb])))
    exact mark_coplanar_of_not_central h (mark h a) (hs a (by simp))

/-- A branch is coplanar up to its first central child, if any. -/
theorem first_central_or_coplanar (h : NodeIndex → ℝ) (s : Word (count h)) :
    (∀ a ∈ s, ¬ Central (mark h a)) ∨
    ∃ (u v : Word (count h)) (a : Label (count h)), s = u++[a]++v ∧
      (∀ b ∈ u, ¬ Central (mark h b)) ∧ Central (mark h a) := by
  induction s with
  | nil => exact Or.inl (by simp)
  | cons a s ih =>
    by_cases hc : Central (mark h a)
    · exact Or.inr ⟨[],s,a,rfl,by simp,hc⟩
    · rcases ih with hUnset | ⟨u,v,b,hS,hPrefix,hb⟩
      · exact Or.inl (by simpa only [List.mem_cons,or_imp,forall_and,forall_eq] using ⟨hc,hUnset⟩)
      · exact Or.inr ⟨a::u,v,b,by rw [hS]; rfl,
          by simpa only [List.mem_cons,or_imp,forall_and,forall_eq] using ⟨hc,hPrefix⟩,hb⟩

end ABG4.PhysicalGroupBranchWords
