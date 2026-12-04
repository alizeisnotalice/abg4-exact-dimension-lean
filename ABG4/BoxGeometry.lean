module

public import ABG4.CubeEdges

@[expose] public section
namespace ABG4.SixFaces
open Set Harmonic MeasureTheory

theorem continuous_faceHeight (f : Face) : Continuous (faceHeight f) := by
  obtain ⟨i, η⟩ := f
  cases η
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

theorem isOpen_inward (f : Face) : IsOpen (inward f) :=
  isOpen_Iio.preimage (continuous_faceHeight f)

theorem convex_cube : Convex ℝ cube := by
  apply convex_iInter
  rintro ⟨i, η⟩
  let coord := PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i
  cases η
  · exact convex_halfSpace_lt (-coord).isLinear  _
  · exact convex_halfSpace_lt coord.isLinear _

theorem center_mem_cube : (0 : Ambient 3) ∈ cube := by
  apply mem_iInter.mpr
  rintro ⟨i, η⟩
  change faceHeight (i, η) 0 < 1/2
  cases η <;> norm_num [faceHeight]

/-- The open window obtained by imposing all five inequalities other than
the given face inequality. -/
def otherInwards (f : Face) : Set (Ambient 3) := ⋂ g, ⋂ (_ : g ≠ f), inward g

theorem isOpen_otherInwards (f : Face) : IsOpen (otherInwards f) :=
  isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun _ => isOpen_inward g

theorem pyramid_subset_otherInwards (f : Face) : pyramid f ⊆ otherInwards f := by
  intro x hx
  exact mem_iInter.mpr fun g => mem_iInter.mpr fun hg =>
    pyramid_subset_other_inward (Ne.symm hg) hx

theorem cube_subset_otherInwards (f : Face) : cube ⊆ otherInwards f := by
  intro x hx
  exact mem_iInter.mpr fun g => mem_iInter.mpr fun _ => mem_iInter.mp hx g

theorem isolated_inter_otherInwards {f : Face} {G : Set (Ambient 3)} (hG : G ⊆ pyramid f) :
    (inward f ∪ G) ∩ otherInwards f = cube ∪ G := by
  ext x
  constructor
  · rintro ⟨hx | hx, hother⟩
    · apply Or.inl (mem_iInter.mpr fun g => ?_)
      by_cases h : g = f
      · simpa only [h] using hx
      · exact mem_iInter.mp (mem_iInter.mp hother g) h
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨Or.inl (mem_iInter.mp hx f), cube_subset_otherInwards f hx⟩
    · exact ⟨Or.inr hx, pyramid_subset_otherInwards f (hG hx)⟩

theorem box_eq_iUnion_singleFace (G : Face → Set (Ambient 3)) :
    cube ∪ (⋃ f, G f) = ⋃ f, (cube ∪ G f) := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨(0, false), Or.inl hx⟩
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨f, Or.inr hf⟩
  · intro hx
    obtain ⟨f, hf | hf⟩ := mem_iUnion.mp hx
    · exact Or.inl hf
    · exact Or.inr (mem_iUnion.mpr ⟨f, hf⟩)

theorem isOpen_box (G : Face → Set (Ambient 3)) (hG : ∀ f, G f ⊆ pyramid f)
    (hIso : ∀ f, IsOpen (inward f ∪ G f)) : IsOpen (cube ∪ (⋃ f, G f)) := by
  rw [box_eq_iUnion_singleFace]
  exact isOpen_iUnion fun f => by
    rw [← isolated_inter_otherInwards (hG f)]
    exact (hIso f).inter (isOpen_otherInwards f)

theorem isConnected_box (G : Face → Set (Ambient 3))
    (hconn : ∀ f, IsPreconnected (cube ∪ G f)) : IsConnected (cube ∪ (⋃ f, G f)) := by
  rw [box_eq_iUnion_singleFace]
  exact ⟨⟨0, mem_iUnion.mpr ⟨(0, false), Or.inl center_mem_cube⟩⟩,
    isPreconnected_iUnion ⟨0, mem_iInter.mpr fun _ => Or.inl center_mem_cube⟩ hconn⟩

/-- Clipping an isolated connected domain by the remaining five inward
inequalities preserves preconnectedness. The removed portion is in the
inward half-space, and the retained part of that half-space is the cube. -/
theorem isPreconnected_singleFace {f : Face} {G : Set (Ambient 3)} (hG : G ⊆ pyramid f)
    (hconn : IsPreconnected (inward f ∪ G)) : IsPreconnected (cube ∪ G) := by
  let U := inward f ∪ G
  have hcut : U ∩ otherInwards f = cube ∪ G := isolated_inter_otherInwards hG
  have cube_of_inward {x : Ambient 3} (hi : x ∈ inward f) (ho : x ∈ otherInwards f) :
      x ∈ cube := by
    refine mem_iInter.mpr fun g => ?_
    by_cases h : g = f
    · simpa only [h] using hi
    · exact mem_iInter.mp (mem_iInter.mp ho g) h
  refine isPreconnected_iff_subset_of_disjoint.mpr fun u v hu hv cover disj => ?_
  have deal (s t : Set (Ambient 3)) (hs : IsOpen s) (ht : IsOpen t)
      (hc : cube ∪ G ⊆ s ∪ t) (hd : (cube ∪ G) ∩ (s ∩ t) = ∅) (left : cube ⊆ s) :
      cube ∪ G ⊆ s ∨ cube ∪ G ⊆ t := by
    have coverU : U ⊆ (s ∪ inward f) ∪ (t ∩ otherInwards f) := by
      rintro x (hi | hg)
      · exact Or.inl (Or.inr hi)
      · rcases hc (Or.inr hg) with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨hx, pyramid_subset_otherInwards f (hG hg)⟩
    have disjU : U ∩ ((s ∪ inward f) ∩ (t ∩ otherInwards f)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hsplit, hxt, hxo⟩
      have hxs : x ∈ s := hsplit.elim id (fun hi => left (cube_of_inward hi hxo))
      have hxd : x ∈ cube ∪ G := hcut ▸ ⟨hx, hxo⟩
      exact notMem_empty x (hd ▸ ⟨hxd, hxs, hxt⟩)
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn _ _ (hs.union (isOpen_inward f))
      (ht.inter (isOpen_otherInwards f)) coverU disjU with H | H
    · apply Or.inl
      intro x hx
      have hx' : x ∈ U ∩ otherInwards f := hcut.symm ▸ hx
      exact (H hx'.1).elim id (fun hi => left (cube_of_inward hi hx'.2))
    · exact Or.inr fun x hx => (H ((hcut.symm ▸ hx : x ∈ U ∩ otherInwards f).1)).1
  rcases isPreconnected_iff_subset_of_disjoint.mp convex_cube.isPreconnected u v hu hv
    (subset_union_left.trans cover) (eq_empty_of_subset_empty (inter_subset_inter_left _ subset_union_left |>.trans disj.le)) with h | h
  · exact deal u v hu hv cover disj h
  · simpa only [or_comm] using deal v u hv hu (by simpa only [union_comm] using cover)
      (by simpa only [inter_comm v u] using disj) h

theorem abs_coordinate_le_of_mem_closure_cube {x : Ambient 3} (hx : x ∈ closure cube)
    (i : Fin 3) : |x.ofLp i| ≤ 1/2 := by
  apply abs_le.mpr
  have upper (η : Bool) : faceHeight (i, η) x ≤ 1/2 := by
    apply closure_minimal (t := {y | faceHeight (i, η) y ≤ 1/2}) ?_ ?_ hx
    · intro y hy
      exact (show faceHeight (i, η) y < 1/2 from mem_iInter.mp hy (i, η)).le
    · exact isClosed_le (continuous_faceHeight _) continuous_const
  have upper_pos := upper true
  have upper_neg := upper false
  exact ⟨by simp [faceHeight] at upper_neg; linarith, upper_pos⟩

theorem weak_pyramid_of_mem_closure {f : Face} {x : Ambient 3} (hx : x ∈ closure (pyramid f))
    (j : Fin 3) (hj : j ≠ f.1) :
    |faceHeight f x-1/2| ≤ (1/5)*(1/2-|x.ofLp j|) := by
  apply closure_minimal (t := {y | |faceHeight f y-1/2| ≤ (1/5)*(1/2-|y.ofLp j|)}) ?_ ?_ hx
  · intro y hy
    exact (hy j hj).le
  · exact isClosed_le ((continuous_faceHeight f).sub continuous_const).abs
      (continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).abs))

theorem isBounded_box (G : Face → Set (Ambient 3)) (hG : ∀ f, G f ⊆ pyramid f) :
    Bornology.IsBounded (cube ∪ (⋃ f, G f)) := by
  apply (Metric.isBounded_closedBall (x := (0 : Ambient 3)) (r := 2)).subset
  intro x hx
  have hc (j : Fin 3) : |x.ofLp j| ≤ 3/5 := by
    rcases hx with hx | hx
    · have h := abs_coordinate_le_of_mem_closure_cube (subset_closure hx) j
      linarith
    · obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      have hw := weak_pyramid_of_mem_closure (subset_closure (hG f hf))
      by_cases h : j = f.1
      · subst j
        obtain ⟨k, hk⟩ := exists_ne f.1
        have ht := abs_le.mp (hw k hk)
        obtain ⟨i, η⟩ := f
        cases η <;> simp [faceHeight] at ht <;>
          exact abs_le.mpr ⟨by linarith [abs_nonneg (x.ofLp k)],
                            by linarith [abs_nonneg (x.ofLp k)]⟩
      · linarith only [hw j h, abs_nonneg (faceHeight f x-1/2)]
  rw [Metric.mem_closedBall, dist_zero_right]
  have H (j : Fin 3) : ‖x.ofLp j‖ ^ 2 ≤ (3/5:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
  have sq : ‖x‖ ^ 2 ≤ (2:ℝ)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin 3, (3/5:ℝ)^2 := Finset.sum_le_sum fun j _ => H j
      _ ≤ _ := by norm_num
  nlinarith only [sq, norm_nonneg x]

/-- The part of the exterior of one isolated domain inside its open
five-half-space observation window. Its isolated exit law is supported
on the corresponding portion of the isolated frontier. -/
def facePatch (G : Face → Set (Ambient 3)) (f : Face) : Set (Ambient 3) :=
  otherInwards f ∩ (inward f ∪ G f)ᶜ

theorem measurable_facePatch (G : Face → Set (Ambient 3)) (f : Face)
    (hIso : IsOpen (inward f ∪ G f)) : MeasurableSet (facePatch G f) :=
  (isOpen_otherInwards f).measurableSet.inter hIso.measurableSet.compl

theorem mem_otherInwards_of_tangential {f : Face} {x : Ambient 3} (hnn : 0 ≤ faceHeight f x)
    (ht : ∀ j : Fin 3, j ≠ f.1 → |x.ofLp j| < 1/2) : x ∈ otherInwards f := by
  refine mem_iInter.mpr fun g => mem_iInter.mpr fun h => ?_
  obtain ⟨i, η⟩ := f
  obtain ⟨j, σ⟩ := g
  by_cases eq : j = i
  · subst j
    change faceHeight (i, σ) x < 1/2
    cases η <;> cases σ <;> simp_all [faceHeight] <;> linarith
  · have ⟨hl, hr⟩ := abs_lt.mp (ht j eq)
    change faceHeight (j, σ) x < 1/2
    cases σ <;> simp [faceHeight] <;> linarith

theorem frontier_box_subset_edges_union_patches (G : Face → Set (Ambient 3))
    (hG : ∀ f, G f ⊆ pyramid f) (hIso : ∀ f, IsOpen (inward f ∪ G f)) :
    frontier (cube ∪ (⋃ f, G f)) ⊆ edgeLines ∪ (⋃ f, facePatch G f) := by
  intro x hx
  rw [frontier, (isOpen_box G hG hIso).interior_eq] at hx
  rcases hx with ⟨hclosure, hout⟩
  rw [closure_union, closure_iUnion_of_finite] at hclosure
  by_cases he : x ∈ edgeLines
  · exact Or.inl he
  apply Or.inr
  suffices H : ∃ f, x ∈ otherInwards f by
    obtain ⟨f, hf⟩ := H
    refine mem_iUnion.mpr ⟨f, hf, fun h => hout ?_⟩
    have one : x ∈ cube ∪ G f := (isolated_inter_otherInwards (hG f)) ▸ ⟨h, hf⟩
    rw [box_eq_iUnion_singleFace]
    exact mem_iUnion.mpr ⟨f, one⟩
  rcases hclosure with hc | hc
  · have hn : x ∉ cube := fun h => hout (Or.inl h)
    obtain ⟨f, hf⟩ : ∃ f, x ∉ inward f := by
      exact not_forall.mp (fun h => hn (mem_iInter.mpr h))
    have hheight : 1/2 ≤ faceHeight f x := le_of_not_gt hf
    have habs : |x.ofLp f.1| = 1/2 := by
      apply le_antisymm (abs_coordinate_le_of_mem_closure_cube hc f.1)
      exact hheight.trans (by obtain ⟨i, η⟩ := f; cases η; exact neg_le_abs _; exact le_abs_self _)
    refine ⟨f, mem_otherInwards_of_tangential (by linarith) fun j hj => ?_⟩
    apply (abs_coordinate_le_of_mem_closure_cube hc j).lt_of_ne
    exact fun e => he (mem_edgeLines_of_two_abs hj e habs)
  · obtain ⟨f, hf⟩ := mem_iUnion.mp hc
    have hw := weak_pyramid_of_mem_closure (closure_mono (hG f) hf)
    obtain ⟨k, hk⟩ := exists_ne f.1
    have hh : 0 ≤ faceHeight f x := by
      linarith only [(abs_le.mp (hw k hk)).1, abs_nonneg (x.ofLp k)]
    refine ⟨f, mem_otherInwards_of_tangential hh fun j hj => ?_⟩
    have hle : |x.ofLp j| ≤ 1/2 := by
      linarith only [hw j hj, abs_nonneg (faceHeight f x-1/2)]
    apply hle.lt_of_ne
    intro eq
    have hz : faceHeight f x = 1/2 := by
      have hor := hw j hj
      rw [eq] at hor
      linarith only [(abs_le.mp hor).1, (abs_le.mp hor).2]
    have habs : |x.ofLp f.1| = 1/2 := by
      obtain ⟨i, η⟩ := f
      cases η
      · change -x.ofLp i = 1/2 at hz
        rw [abs_of_neg (by linarith)]
        exact hz
      · change x.ofLp i = 1/2 at hz
        rw [hz, abs_of_nonneg (by norm_num)]
    exact he (mem_edgeLines_of_two_abs hj eq habs)

end ABG4.SixFaces
