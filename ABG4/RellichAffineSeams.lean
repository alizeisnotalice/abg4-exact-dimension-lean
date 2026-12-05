module

public import ABG4.PhysicalStage
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local geometry of finite affine selections

Off the coincidences between distinct affine heights, a continuous selection
has one fixed height on a connected region. In a ball split by one seam it
has one height on each side, and their order reverses across the seam.
-/

@[expose] public section

namespace ABG4.Rellich

open AffineMap Filter Metric Set
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]

/-- A continuous selection of finitely many affine functions is one fixed
affine function on a connected set where distinct functions do not coincide. -/
theorem exists_eqOn_affine_of_preconnected (L : ι → E →ᵃ[ℝ] ℝ) {f : E → ℝ}
    (hf : Continuous f) {s : Set E} (hs : IsPreconnected s) (hne : s.Nonempty)
    (hselect : ∀ y ∈ s, ∃ i, f y = L i y)
    (hsep : ∀ y ∈ s, ∀ i j, L i y = L j y → L i = L j) :
    ∃ i, EqOn f (L i) s := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hix⟩ := hselect x hx
  let U : Set E := {y | f y = L i y}
  let V : Set E := ⋃ j : {j // L j ≠ L i}, {y | f y = L j y}
  have hU : IsClosed U := isClosed_eq hf (L i).continuous_of_finiteDimensional
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j ↦
    isClosed_eq hf (L j).continuous_of_finiteDimensional
  have hcover : s ⊆ U ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := hselect y hy
    by_cases heq : L j = L i
    · exact Or.inl (show f y = L i y by simpa only [heq] using hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, heq⟩, hj⟩)
  have hdisj : s ∩ (U ∩ V) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro y ⟨hy, hyU, hyV⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyV
    exact j.property (hsep y hy j i (hj.symm.trans hyU))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs U V hU hV hcover hdisj with h | h
  · exact ⟨i, h⟩
  · exact False.elim (eq_empty_iff_forall_notMem.mp hdisj x ⟨hx, hix, h hx⟩)

omit [FiniteDimensional ℝ E] in
private theorem affine_pos_mem_closure {A : E →ᵃ[ℝ] ℝ} {x : E}
    (hx : A x = 0) {z : E} (hz : 0 < A z) : x ∈ closure {y : E | 0 < A y} := by
  apply closure_mono _ (segment_subset_closure_openSegment (left_mem_segment ℝ x z))
  rw [openSegment_eq_image_lineMap]
  rintro y ⟨t, ht, rfl⟩
  change 0 < A (lineMap x z t)
  rw [A.apply_lineMap, lineMap_apply_ring, hx, mul_zero, zero_add]
  exact mul_pos ht.1 hz

omit [FiniteDimensional ℝ E] in
private theorem affine_linear_pos_exists {A : E →ᵃ[ℝ] ℝ} {x : E}
    (hA : A.linear ≠ 0) (hx : A x = 0) : ∃ z, 0 < A z := by
  obtain ⟨v, hv⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr hA)
  have hv' : A.linear v ≠ 0 := by simpa using hv
  refine ⟨(A.linear v)⁻¹ • v +ᵥ x, ?_⟩
  rw [A.map_vadd, hx, vadd_eq_add, add_zero, map_smul, smul_eq_mul, inv_mul_cancel₀ hv']
  exact zero_lt_one

omit [FiniteDimensional ℝ E] in
private theorem affine_reflect_apply (A : E →ᵃ[ℝ] ℝ) (x y : E) :
    A (lineMap x y (-1 : ℝ)) = 2 * A x - A y := by
  rw [A.apply_lineMap, lineMap_apply_ring]
  ring

omit [FiniteDimensional ℝ E] in
private theorem affine_reflect_mem_ball {x y : E} {r : ℝ} (hy : y ∈ ball x r) :
    lineMap x y (-1 : ℝ) ∈ ball x r := by
  simpa [mem_ball, dist_lineMap_left, dist_comm x y] using hy

private theorem affine_le_or_ge_of_preconnected (A B : E →ᵃ[ℝ] ℝ) {s : Set E}
    (hs : IsPreconnected s) (hne : ∀ y ∈ s, A y ≠ B y) :
    (∀ y ∈ s, A y ≤ B y) ∨ (∀ y ∈ s, B y ≤ A y) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mp hs {y | A y ≤ B y} {y | B y ≤ A y}
    (isClosed_le A.continuous_of_finiteDimensional B.continuous_of_finiteDimensional)
    (isClosed_le B.continuous_of_finiteDimensional A.continuous_of_finiteDimensional)
  · intro y _
    exact le_total (A y) (B y)
  · refine eq_empty_iff_forall_notMem.mpr ?_
    rintro y ⟨hy, hAB, hBA⟩
    exact hne y hy (le_antisymm hAB hBA)

/-- If all coincidences of distinct marked affine functions in a ball are
contained in a single genuine affine seam through its center, a continuous
selection agrees with one fixed mark on each closed side within the ball.
The two traces agree along the seam and the selection is their minimum or
their maximum throughout the ball. -/
theorem exists_two_affine_on_ball_of_seam (L : ι → E →ᵃ[ℝ] ℝ) {f : E → ℝ}
    (hf : Continuous f) {x : E} {r : ℝ} (hr : 0 < r) (A : E →ᵃ[ℝ] ℝ)
    (hA : A.linear ≠ 0) (hx : A x = 0)
    (hselect : ∀ y ∈ ball x r, ∃ i, f y = L i y)
    (hsep : ∀ y ∈ ball x r, A y ≠ 0 → ∀ i j, L i y = L j y → L i = L j) :
    ∃ i j,
      EqOn f (L i) (ball x r ∩ {y | 0 ≤ A y}) ∧
      EqOn f (L j) (ball x r ∩ {y | A y ≤ 0}) ∧
      (EqOn f (fun y ↦ min (L i y) (L j y)) (ball x r) ∨
        EqOn f (fun y ↦ max (L i y) (L j y)) (ball x r)) := by
  let Spos := ball x r ∩ {y | 0 < A y}
  let Sneg := ball x r ∩ {y | A y < 0}
  have hposConv : Convex ℝ Spos := (convex_ball x r).inter ((convex_Ioi 0).affine_preimage A)
  have hnegConv : Convex ℝ Sneg := (convex_ball x r).inter ((convex_Iio 0).affine_preimage A)
  obtain ⟨z, hz⟩ := affine_linear_pos_exists hA hx
  have hzc : 0 < (-A) (lineMap x z (-1 : ℝ)) := by
    change 0 < -A (lineMap x z (-1 : ℝ))
    rw [affine_reflect_apply, hx]
    linarith
  have hposClosure {y} (hy : y ∈ ball x r) (hyA : 0 ≤ A y) : y ∈ closure Spos := by
    apply isOpen_ball.inter_closure
    refine ⟨hy, ?_⟩
    rcases hyA.eq_or_lt with h | h
    · exact affine_pos_mem_closure h.symm hz
    · exact subset_closure h
  have hnegClosure {y} (hy : y ∈ ball x r) (hyA : A y ≤ 0) : y ∈ closure Sneg := by
    apply isOpen_ball.inter_closure
    refine ⟨hy, ?_⟩
    rcases hyA.eq_or_lt with h | h
    · have hyzero : (-A) y = 0 := by change -A y = 0; rw [h, neg_zero]
      simpa only [FunLike.coe_neg, Pi.neg_apply, neg_pos] using affine_pos_mem_closure hyzero hzc
    · exact subset_closure h
  have hxball : x ∈ ball x r := mem_ball_self hr
  have hnpos : Spos.Nonempty := closure_nonempty_iff.mp ⟨x, hposClosure hxball hx.ge⟩
  have hnneg : Sneg.Nonempty := closure_nonempty_iff.mp ⟨x, hnegClosure hxball hx.le⟩
  obtain ⟨i, hi⟩ := exists_eqOn_affine_of_preconnected L hf hposConv.isPreconnected hnpos
    (fun y hy ↦ hselect y hy.1) (fun y hy ↦ hsep y hy.1 (ne_of_gt hy.2))
  obtain ⟨j, hj⟩ := exists_eqOn_affine_of_preconnected L hf hnegConv.isPreconnected hnneg
    (fun y hy ↦ hselect y hy.1) (fun y hy ↦ hsep y hy.1 (ne_of_lt hy.2))
  have hi' : EqOn f (L i) (ball x r ∩ {y | 0 ≤ A y}) := fun y hy ↦
    closure_minimal hi (isClosed_eq hf (L i).continuous_of_finiteDimensional) (hposClosure hy.1 hy.2)
  have hj' : EqOn f (L j) (ball x r ∩ {y | A y ≤ 0}) := fun y hy ↦
    closure_minimal hj (isClosed_eq hf (L j).continuous_of_finiteDimensional) (hnegClosure hy.1 hy.2)
  have heq {y} (hy : y ∈ ball x r) (hyA : A y = 0) : L i y = L j y :=
    (hi' ⟨hy, hyA.ge⟩).symm.trans (hj' ⟨hy, hyA.le⟩)
  refine ⟨i, j, hi', hj', ?_⟩
  have hreflect {y} (hy : y ∈ ball x r) (hyA : A y < 0) : lineMap x y (-1 : ℝ) ∈ Spos := by
    refine ⟨affine_reflect_mem_ball hy, ?_⟩
    change 0 < A (lineMap x y (-1 : ℝ))
    rw [affine_reflect_apply, hx]
    linarith
  have reflect_order {B C : E →ᵃ[ℝ] ℝ} (hBC : B x = C x) {y : E}
      (hy : B (lineMap x y (-1 : ℝ)) ≤ C (lineMap x y (-1 : ℝ))) : C y ≤ B y := by
    rw [affine_reflect_apply, affine_reflect_apply, hBC] at hy
    linarith
  have min_of_pos_le (h : ∀ y ∈ Spos, L i y ≤ L j y) :
      EqOn f (fun y ↦ min (L i y) (L j y)) (ball x r) := by
    intro y hy
    rcases lt_trichotomy (A y) 0 with hyA | hyA | hyA
    · simp only [min_eq_right (reflect_order (heq hxball hx) (h _ (hreflect hy hyA)))]
      exact hj ⟨hy, hyA⟩
    · simp only [heq hy hyA, min_self]
      exact hj' ⟨hy, hyA.le⟩
    · simp only [min_eq_left (h _ ⟨hy, hyA⟩)]
      exact hi ⟨hy, hyA⟩
  by_cases hij : L i = L j
  · exact Or.inl (min_of_pos_le fun y _ ↦ le_of_eq (congrArg (fun g : E →ᵃ[ℝ] ℝ ↦ g y) hij))
  rcases affine_le_or_ge_of_preconnected (L i) (L j) hposConv.isPreconnected
    (fun y hy he ↦ hij (hsep y hy.1 (ne_of_gt hy.2) i j he)) with h | h
  · exact Or.inl (min_of_pos_le h)
  · right
    intro y hy
    rcases lt_trichotomy (A y) 0 with hyA | hyA | hyA
    · simp only [max_eq_right (reflect_order (heq hxball hx).symm (h _ (hreflect hy hyA)))]
      exact hj ⟨hy, hyA⟩
    · simp only [heq hy hyA, max_self]
      exact hj' ⟨hy, hyA.le⟩
    · simp only [max_eq_left (h _ ⟨hy, hyA⟩)]
      exact hi ⟨hy, hyA⟩

section CapProfile

open ABG4.PhysicalStage Harmonic

/-- The coincidence set of two marked affine heights as an affine subspace. -/
noncomputable def capProfileCoincidence (P : CapProfile) (i j : Fin P.cellCount) :
    AffineSubspace ℝ (Ambient 2) :=
  ({0} : AffineSubspace ℝ ℝ).comap (P.affineHeight i - P.affineHeight j)

@[simp]
theorem mem_capProfileCoincidence (P : CapProfile) (i j : Fin P.cellCount) (x : Ambient 2) :
    x ∈ capProfileCoincidence P i j ↔ P.affineHeight i x = P.affineHeight j x := by
  simp [capProfileCoincidence, sub_eq_zero]

theorem isClosed_capProfileCoincidence (P : CapProfile) (i j : Fin P.cellCount) :
    IsClosed (capProfileCoincidence P i j : Set (Ambient 2)) := by
  have h : (capProfileCoincidence P i j : Set (Ambient 2)) =
      {y | P.affineHeight i y = P.affineHeight j y} := by
    ext y
    exact mem_capProfileCoincidence P i j y
  rw [h]
  exact isClosed_eq (P.affineHeight i).continuous_of_finiteDimensional
    (P.affineHeight j).continuous_of_finiteDimensional

private theorem capProfileCoincidence_ne_top (P : CapProfile) {i j : Fin P.cellCount}
    (hij : P.affineHeight i ≠ P.affineHeight j) : capProfileCoincidence P i j ≠ ⊤ := by
  intro htop
  exact hij (AffineMap.ext fun y ↦ (mem_capProfileCoincidence P i j y).mp
    (htop ▸ AffineSubspace.mem_top ℝ (Ambient 2) y))

private theorem capProfile_affineHeight_sub_linear_ne_zero (P : CapProfile)
    {i j : Fin P.cellCount} (hij : P.affineHeight i ≠ P.affineHeight j)
    {x : Ambient 2} (hx : x ∈ capProfileCoincidence P i j) :
    (P.affineHeight i - P.affineHeight j).linear ≠ 0 := by
  intro h
  have hzero : (P.affineHeight i - P.affineHeight j) x = 0 :=
    sub_eq_zero.mpr ((mem_capProfileCoincidence P i j x).mp hx)
  exact hij (sub_eq_zero.mp (AffineMap.ext_linear h hzero))

/-- Every nonempty proper coincidence of marked affine heights is a planar line. -/
theorem finrank_capProfileCoincidence (P : CapProfile) {i j : Fin P.cellCount}
    (hij : P.affineHeight i ≠ P.affineHeight j) {x : Ambient 2}
    (hx : x ∈ capProfileCoincidence P i j) :
    Module.finrank ℝ (capProfileCoincidence P i j).direction = 1 := by
  have hne : capProfileCoincidence P i j ≠ ⊥ :=
    (capProfileCoincidence P i j).nonempty_iff_ne_bot.mp ⟨x, hx⟩
  have hker : (capProfileCoincidence P i j).direction =
      LinearMap.ker (P.affineHeight i - P.affineHeight j).linear := by
    unfold capProfileCoincidence at hne ⊢
    rw [AffineSubspace.direction_comap hne, AffineSubspace.direction_singleton]
    rfl
  have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero
    (capProfile_affineHeight_sub_linear_ne_zero P hij hx)
  rw [show Module.finrank ℝ (Ambient 2) = 2 by simp] at hrank
  rw [hker]
  omega

private theorem subsingleton_affine_inf_of_ne_of_ne_top (S T : AffineSubspace ℝ (Ambient 2))
    (hST : S ≠ T) (hS : S ≠ ⊤) (hT : T ≠ ⊤) :
    ((S ⊓ T : AffineSubspace ℝ (Ambient 2)) : Set (Ambient 2)).Subsingleton := by
  intro x hx y hy
  have hlt : S ⊓ T < S ∨ S ⊓ T < T := by
    rcases lt_or_eq_of_le (inf_le_left : S ⊓ T ≤ S) with h | h
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ lt_of_le_of_ne (h ▸ inf_le_right) hST)
  have hzero {U : AffineSubspace ℝ (Ambient 2)} (hU : U ≠ ⊤) (h : S ⊓ T < U) :
      Module.finrank ℝ (S ⊓ T).direction = 0 := by
    have h₁ := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty h ⟨x, hx⟩)
    have hxU : x ∈ U := h.le hx
    have hdir := AffineSubspace.direction_lt_of_nonempty (lt_top_iff_ne_top.mpr hU) ⟨x, hxU⟩
    have h₂ := Submodule.finrank_lt_finrank_of_lt hdir
    rw [AffineSubspace.direction_top, finrank_top,
      show Module.finrank ℝ (Ambient 2) = 2 by simp] at h₂
    omega
  have hbot : (S ⊓ T).direction = ⊥ := Submodule.finrank_eq_zero.mp
    (hlt.elim (hzero hS) (hzero hT))
  have hxy := (S ⊓ T).vsub_mem_direction hx hy
  rw [hbot, Submodule.mem_bot] at hxy
  exact vsub_eq_zero_iff_eq.mp hxy

/-- Points where two distinct nontrivial marked coincidence seams meet. -/
def capProfileAffineJunctions (P : CapProfile) : Set (Ambient 2) :=
  {x | ∃ i j k l, P.affineHeight i ≠ P.affineHeight j ∧ P.affineHeight k ≠ P.affineHeight l ∧
    capProfileCoincidence P i j ≠ capProfileCoincidence P k l ∧
    x ∈ capProfileCoincidence P i j ∧ x ∈ capProfileCoincidence P k l}

theorem finite_capProfileAffineJunctions (P : CapProfile) : (capProfileAffineJunctions P).Finite := by
  let Index := Fin P.cellCount × Fin P.cellCount
  let S (p : Index) := capProfileCoincidence P p.1 p.2
  let I := {p : Index × Index // P.affineHeight p.1.1 ≠ P.affineHeight p.1.2 ∧
    P.affineHeight p.2.1 ≠ P.affineHeight p.2.2 ∧ S p.1 ≠ S p.2}
  let U (p : I) : Set (Ambient 2) := (S p.1.1 ⊓ S p.1.2 : AffineSubspace ℝ (Ambient 2))
  refine (finite_iUnion (f := U) fun p ↦ ?_).subset ?_
  · exact (subsingleton_affine_inf_of_ne_of_ne_top _ _ p.2.2.2
      (capProfileCoincidence_ne_top P p.2.1) (capProfileCoincidence_ne_top P p.2.2.1)).finite
  · rintro x ⟨i, j, k, l, hij, hkl, hne, hx, hx'⟩
    exact mem_iUnion.mpr ⟨⟨((i, j), (k, l)), hij, hkl, hne⟩, hx, hx'⟩

private theorem capProfile_select (P : CapProfile) (y : Ambient 2) :
    ∃ i, P.height y = P.affineHeight i y := by
  obtain ⟨i, hi⟩ := P.exists_cell y
  exact ⟨i, P.height_eq hi⟩

/-- Off all coincidences of distinct affine heights the cap is affine on a ball. -/
theorem capProfile_locally_affine_of_no_coincidence (P : CapProfile) (x : Ambient 2)
    (hx : ∀ i j, P.affineHeight i ≠ P.affineHeight j → x ∉ capProfileCoincidence P i j) :
    ∃ (i : Fin P.cellCount) (r : ℝ), 0 < r ∧ EqOn P.height (P.affineHeight i) (ball x r) := by
  have hnear : ∀ᶠ y in 𝓝 x,
      ∀ i j, P.affineHeight i ≠ P.affineHeight j → y ∉ capProfileCoincidence P i j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : P.affineHeight i = P.affineHeight j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · have h : ∀ᶠ y in 𝓝 x, y ∉ capProfileCoincidence P i j :=
        (isClosed_capProfileCoincidence P i j).isOpen_compl.mem_nhds (hx i j hij)
      exact h.mono fun _ hy _ ↦ hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨i, hi⟩ := exists_eqOn_affine_of_preconnected P.affineHeight P.continuous_height
    (convex_ball x r).isPreconnected ⟨x, mem_ball_self hr⟩ (fun y _ ↦ capProfile_select P y)
    (fun y hy i j he ↦ not_not.mp fun hne ↦ hball hy i j hne ((mem_capProfileCoincidence P i j y).mpr he))
  exact ⟨i, r, hr, hi⟩

/-- At a point of exactly one distinct coincidence seam, shrink a ball to
exclude all other seams. The cap is the minimum or maximum of two marked
affine heights on that ball. The marks agree along the seam in the ball. -/
theorem capProfile_locally_min_or_max_of_unique_coincidence (P : CapProfile) (x : Ambient 2)
    (a b : Fin P.cellCount) (hab : P.affineHeight a ≠ P.affineHeight b)
    (hx : x ∈ capProfileCoincidence P a b)
    (hunique : ∀ i j, P.affineHeight i ≠ P.affineHeight j → x ∈ capProfileCoincidence P i j →
      capProfileCoincidence P i j = capProfileCoincidence P a b) :
    ∃ (i j : Fin P.cellCount) (r : ℝ), 0 < r ∧
      EqOn P.height (P.affineHeight i) (ball x r ∩ {y | P.affineHeight b y ≤ P.affineHeight a y}) ∧
      EqOn P.height (P.affineHeight j) (ball x r ∩ {y | P.affineHeight a y ≤ P.affineHeight b y}) ∧
      (EqOn P.height (fun y ↦ min (P.affineHeight i y) (P.affineHeight j y)) (ball x r) ∨
        EqOn P.height (fun y ↦ max (P.affineHeight i y) (P.affineHeight j y)) (ball x r)) := by
  let A := P.affineHeight a - P.affineHeight b
  have hAx : A x = 0 := sub_eq_zero.mpr ((mem_capProfileCoincidence P a b x).mp hx)
  have hA : A.linear ≠ 0 := capProfile_affineHeight_sub_linear_ne_zero P hab hx
  have hnear : ∀ᶠ y in 𝓝 x,
      ∀ i j, P.affineHeight i ≠ P.affineHeight j →
        capProfileCoincidence P i j ≠ capProfileCoincidence P a b →
          y ∉ capProfileCoincidence P i j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : P.affineHeight i ≠ P.affineHeight j ∧
        capProfileCoincidence P i j ≠ capProfileCoincidence P a b
    · have hx' : x ∉ capProfileCoincidence P i j := fun hmem ↦ h.2 (hunique i j h.1 hmem)
      have hnear' : ∀ᶠ y in 𝓝 x, y ∉ capProfileCoincidence P i j :=
        (isClosed_capProfileCoincidence P i j).isOpen_compl.mem_nhds hx'
      exact hnear'.mono fun _ hy _ _ ↦ hy
    · exact Eventually.of_forall fun _ h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsep : ∀ y ∈ ball x r, A y ≠ 0 → ∀ i j,
      P.affineHeight i y = P.affineHeight j y → P.affineHeight i = P.affineHeight j := by
    intro y hy hyA i j he
    by_contra hne
    have hymem := (mem_capProfileCoincidence P i j y).mpr he
    by_cases hs : capProfileCoincidence P i j = capProfileCoincidence P a b
    · exact hyA (sub_eq_zero.mpr ((mem_capProfileCoincidence P a b y).mp (hs ▸ hymem)))
    · exact hball hy i j hne hs hymem
  obtain ⟨i, j, hi, hj, hminmax⟩ := exists_two_affine_on_ball_of_seam P.affineHeight
    P.continuous_height hr A hA hAx (fun y _ ↦ capProfile_select P y) hsep
  refine ⟨i, j, r, hr, ?_, ?_, hminmax⟩
  · intro y hy
    exact hi ⟨hy.1, sub_nonneg.mpr hy.2⟩
  · intro y hy
    exact hj ⟨hy.1, sub_nonpos.mpr hy.2⟩

/-- Away from the finite set of junctions a marked cap is locally the minimum
or maximum of two marked affine heights. The one-mark case takes them equal. -/
theorem capProfile_locally_min_or_max_off_affineJunctions (P : CapProfile) (x : Ambient 2)
    (hx : x ∉ capProfileAffineJunctions P) :
    ∃ (i j : Fin P.cellCount) (r : ℝ), 0 < r ∧
      (EqOn P.height (fun y ↦ min (P.affineHeight i y) (P.affineHeight j y)) (ball x r) ∨
        EqOn P.height (fun y ↦ max (P.affineHeight i y) (P.affineHeight j y)) (ball x r)) := by
  by_cases h : ∃ a b, P.affineHeight a ≠ P.affineHeight b ∧ x ∈ capProfileCoincidence P a b
  · obtain ⟨a, b, hab, habx⟩ := h
    have hu : ∀ i j, P.affineHeight i ≠ P.affineHeight j → x ∈ capProfileCoincidence P i j →
        capProfileCoincidence P i j = capProfileCoincidence P a b := by
      intro i j hij hmem
      by_contra hne
      exact hx ⟨i, j, a, b, hij, hab, hne, hmem, habx⟩
    obtain ⟨i, j, r, hr, _, _, hminmax⟩ :=
      capProfile_locally_min_or_max_of_unique_coincidence P x a b hab habx hu
    exact ⟨i, j, r, hr, hminmax⟩
  · obtain ⟨i, r, hr, ha⟩ := capProfile_locally_affine_of_no_coincidence P x
      (fun i j hij hmem ↦ h ⟨i, j, hij, hmem⟩)
    exact ⟨i, i, r, hr, Or.inl (by simpa only [min_self] using ha)⟩

end CapProfile

end ABG4.Rellich
