module

public import ABG4.MixedPhaseGeometry
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace ABG4.ChildCoverageGeometry

open Set Filter Metric Harmonic SixFaces PhysicalStage OrganizedSites PhysicalMixedLayout
open OctadicWhitney RoundedGenerator
open scoped Topology

/-- Windows of vanishing radius around a closed set can accumulate away from
that set only in the closure of one of the windows. -/
theorem closure_iUnion_subset_of_small_radius {X ι : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsClosed K) {A : ι → Set X} {c : ι → X} {r : ι → ℝ}
    (hc : ∀ i, c i ∈ K) (hr : ∀ ε > 0, {i | ε ≤ r i}.Finite)
    (hA : ∀ i, A i ⊆ closedBall (c i) (r i)) :
    closure (⋃ i, A i) ⊆ K ∪ ⋃ i, closure (A i) := by
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  right
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxK
  let I := {i | ε / 2 ≤ r i}
  let : Finite I := (hr (ε / 2) (half_pos hε)).to_subtype
  have hclosed : IsClosed (⋃ i : I, closure (A i)) :=
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hx' : x ∈ closure (⋃ i : I, closure (A i)) := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx
      (min δ (ε / 2)) (lt_min hδ (half_pos hε))
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    have hi : i ∈ I := by
      by_contra hin
      have hir : r i < ε / 2 := lt_of_not_ge hin
      have hyc := Metric.mem_closedBall.mp (hA i hyi)
      have hxc : dist x (c i) < ε := by
        have hxy' := hxy.trans_le (min_le_right δ (ε / 2))
        linarith only [hxy', hir, hyc, dist_triangle x y (c i)]
      exact (hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hxc))) (hc i)
    exact ⟨y, mem_iUnion.mpr ⟨⟨i, hi⟩, subset_closure hyi⟩,
      hxy.trans_le (min_le_left _ _)⟩
  rw [hclosed.closure_eq] at hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Transfer a closure calculation inside an open window. -/
private theorem mem_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X]
    {S W : Set X} {x : X} (hW : IsOpen W) (hx : x ∈ W) (hS : x ∈ closure S) :
    x ∈ closure (S ∩ W) := by
  apply _root_.mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨y, ⟨hyV, hyW⟩, hyS⟩ := _root_.mem_closure_iff.mp hS (V ∩ W) (hV.inter hW) ⟨hxV, hx⟩
  exact ⟨y, hyV, hyS, hyW⟩

private theorem horizontalPyramid_coord_bound {x : Ambient 3} (hx : x ∈ horizontalPyramid)
    (j : Fin 3) : |x.ofLp j| ≤ 1 / 2 := by
  have h0 := hx 0
  have h1 := hx 1
  change |x.ofLp 2| < (1 / 5 : ℝ) * (1 / 2 - |x.ofLp 0|) at h0
  change |x.ofLp 2| < (1 / 5 : ℝ) * (1 / 2 - |x.ofLp 1|) at h1
  fin_cases j
  · change |x.ofLp 0| ≤ _
    linarith only [h0, abs_nonneg (x.ofLp 2)]
  · change |x.ofLp 1| ≤ _
    linarith only [h1, abs_nonneg (x.ofLp 2)]
  · change |x.ofLp 2| ≤ _
    linarith only [h0, abs_nonneg (x.ofLp 0)]

private theorem horizontalPyramid_dist_zero {x : Ambient 3} (hx : x ∈ horizontalPyramid) :
    dist x 0 ≤ 1 := by
  apply (sq_le_sq₀ dist_nonneg (by norm_num)).mp
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
  have h (j : Fin 3) : dist (x.ofLp j) (0 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [Real.dist_eq, sub_zero]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (horizontalPyramid_coord_bound hx j)
  change dist (x.ofLp 0) 0 ^ 2 + dist (x.ofLp 1) 0 ^ 2 + dist (x.ofLp 2) 0 ^ 2 ≤ _
  linarith only [h 0, h 1, h 2]

private theorem placement_center_mem_ball (s : OctadicPlacement) :
    s.chart '' horizontalPyramid ⊆ closedBall s.center (octadicScale s.exponent) := by
  rintro _ ⟨x, hx, rfl⟩
  apply mem_closedBall.mpr
  have hz : s.place 0 = s.center := by simp [OctadicPlacement.place]
  change dist (s.place x) s.center ≤ _
  rw [← hz, s.dist_place]
  simpa using mul_le_mul_of_nonneg_left (horizontalPyramid_dist_zero hx) (octadicScale_pos _).le

private theorem small_octadic_scale (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, octadicScale n < ε := by
  have h : Tendsto octadicScale atTop (𝓝 0) := by
    unfold octadicScale
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 8⁻¹)
        (by norm_num : (8 : ℝ)⁻¹ < 1))
  exact Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hε))

private theorem closure_pyramid_nonnegative_subset_oldFluid :
    closure horizontalPyramid ∩ {z : Ambient 3 | 0 ≤ z.ofLp 2} ⊆ closure oldFluid := by
  rintro x ⟨hx, hxz⟩
  obtain ⟨o, ho, hoz⟩ := oldFluid_nonempty
  have hs : openSegment ℝ o x ⊆ oldFluid := by
    intro y hy
    refine ⟨?_, ?_⟩
    · have hInt : o ∈ interior horizontalPyramid := by rwa [isOpen_horizontalPyramid.interior_eq]
      exact interior_subset
        (convex_horizontalPyramid.openSegment_interior_closure_subset_interior hInt hx hy)
    · obtain ⟨a, b, ha, hb, _, rfl⟩ := hy
      change 0 < a * o.ofLp 2 + b * x.ofLp 2
      exact add_pos_of_pos_of_nonneg (mul_pos ha hoz) (mul_nonneg hb.le hxz)
  exact closure_mono hs (segment_subset_closure_openSegment (right_mem_segment ℝ o x))

private theorem zero_mem_closure_oldFluid : (0 : Ambient 3) ∈ closure oldFluid := by
  apply closure_pyramid_nonnegative_subset_oldFluid
  refine ⟨subset_closure ?_, ?_⟩
  · intro j
    change |(0 : ℝ)| < (1 / 5 : ℝ) * (1 / 2 - |0|)
    norm_num
  · change (0 : ℝ) ≤ 0
    rfl

private theorem closure_graphCap_height (P : CapProfile) :
    closure (graphCap P) ⊆ {z : Ambient 3 | P.height (dropLast z) ≤ z.ofLp 2} :=
  closure_minimal (fun z hz => show P.height (dropLast z) ≤ z.ofLp 2 from hz.2.le)
    (isClosed_le (P.continuous_height.comp (continuous_dropLast 2))
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

section Layout

variable {count : ℕ → ℕ} {R : Rules count} {L : Layout R} {p : ℝ}
  {positive : CapProfile}

/-- The indexed site corresponding to an address. -/
private noncomputable abbrev siteAt (w : R.Address) := L.numbered.site (R.index w)

private abbrev Eligible (w : R.Address) := {a : Label count // R.allowed w.val a}

private def childAt (w : R.Address) (a : Eligible w) := R.extend w a.property

private noncomputable def branch (w : R.Address) : Set (Ambient 3) :=
  ⋃ v : {v : R.Address // w.val <+: v.val}, siteCap p positive (siteAt (L := L) v)

private theorem branch_subset_window (G : L.Geometry p positive) (w : R.Address) :
    branch (L := L) (p := p) (positive := positive) w ⊆ L.window w := by
  apply iUnion_subset
  intro v
  exact (siteCap_subset_window p positive _).trans (G.windows.nested_of_prefix v.property)

private theorem exists_child_prefix {w v : R.Address} (h : w.val <+: v.val) (hne : w ≠ v) :
    ∃ a : Eligible w, (childAt w a).val <+: v.val := by
  obtain ⟨s, hs⟩ := h
  cases s with
  | nil =>
    simp only [List.append_nil] at hs
    exact (hne (Subtype.ext hs)).elim
  | cons a s =>
    have hp : w.val ++ [a] <+: v.val := ⟨s, by rw [List.append_assoc]; exact hs⟩
    obtain ⟨_, ha⟩ := Valid.append_singleton_iff.mp (Valid.of_prefix hp v.property)
    exact ⟨⟨a, ha⟩, hp⟩

private theorem branch_eq (w : R.Address) :
    branch (L := L) (p := p) (positive := positive) w =
      siteCap p positive (siteAt (L := L) w) ∪
        ⋃ a : Eligible w, branch (L := L) (p := p) (positive := positive) (childAt w a) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨v, hv⟩ := mem_iUnion.mp hz
    by_cases he : w = v.val
    · exact Or.inl (he.symm ▸ hv)
    · obtain ⟨a, ha⟩ := exists_child_prefix v.property he
      exact Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨⟨v, ha⟩, hv⟩⟩)
  · rintro z (hz | hz)
    · exact mem_iUnion.mpr ⟨⟨w, ⟨[], List.append_nil _⟩⟩, hz⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      obtain ⟨v, hv⟩ := mem_iUnion.mp ha
      have hp : w.val <+: (childAt w a).val := List.prefix_append _ _
      exact mem_iUnion.mpr ⟨⟨v, hp.trans v.property⟩, hv⟩

private theorem siteCap_subset_fluidStage {n m : ℕ} (h : n < m) :
    siteCap p positive (L.numbered.site n) ⊆ fluidStage p positive L.numbered.site m := by
  have hcap : siteCap p positive (L.numbered.site n) ⊆
      fluidStage p positive L.numbered.site (n + 1) := by
    rw [fluidStage_succ]
    exact subset_union_right
  exact hcap.trans (fluidStage_monotone p positive L.numbered.site h)

private theorem full_fluid_inter_window (G : L.Geometry p positive) (w : R.Address) :
    horizontalRoot (graft p positive L.numbered.site) ∩ L.window w =
      branch (L := L) (p := p) (positive := positive) w := by
  let m := R.index w
  have hstage : fluidStage p positive L.numbered.site (m+1) ∩ L.window w =
      siteCap p positive (siteAt (L := L) w) :=
    fluidStage_succ_inter_window p positive L.numbered.site m (G.facetIncidence.actual_stage_flat m)
  have hcap (n : ℕ) : siteCap p positive (L.numbered.site n) ∩ L.window w ⊆
      branch (L := L) (p := p) (positive := positive) w := by
    rintro z ⟨hz, hzw⟩
    by_cases hn : n ≤ m
    · have h := siteCap_subset_fluidStage (L := L) (p := p) (positive := positive)
        (Nat.lt_succ_of_le hn) hz
      exact mem_iUnion.mpr ⟨⟨w, ⟨[], List.append_nil _⟩⟩, hstage ▸ ⟨h, hzw⟩⟩
    · let v := R.enumeration n
      have hv : R.index v = n := R.index_enumeration n
      have hnv : ¬ v.val <+: w.val := fun h => hn (hv ▸ R.index_le_of_prefix h)
      have hzv : z ∈ L.window v := by
        change z ∈ siteWindow (L.numbered.site (R.index v))
        rw [hv]
        exact siteCap_subset_window p positive _ hz
      have hwv : w.val <+: v.val := by
        by_contra hp
        exact (Set.disjoint_left.mp (G.windows.incomparable_disjoint hp hnv)) hzw hzv
      rw [← hv] at hz
      exact mem_iUnion.mpr ⟨⟨v, hwv⟩, hz⟩
  have hall (k : ℕ) : fluidStage p positive L.numbered.site k ∩ L.window w ⊆
      branch (L := L) (p := p) (positive := positive) w := by
    induction k with
    | zero =>
      intro z hz
      have h : z ∈ fluidStage p positive L.numbered.site (m+1) :=
        fluidStage_monotone p positive L.numbered.site (Nat.zero_le _) hz.1
      exact mem_iUnion.mpr ⟨⟨w, ⟨[], List.append_nil _⟩⟩, hstage ▸ ⟨h, hz.2⟩⟩
    | succ k ih =>
      rw [fluidStage_succ, union_inter_distrib_right]
      exact union_subset ih (hcap k)
  apply le_antisymm
  · rw [← fluidStage_union]
    rintro z ⟨hz, hzw⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact hall k ⟨hk, hzw⟩
  · intro z hz
    have hzw := branch_subset_window G w hz
    obtain ⟨v, hv⟩ := mem_iUnion.mp hz
    rw [← fluidStage_union]
    refine ⟨mem_iUnion.mpr ⟨R.index v.val + 1, ?_⟩, hzw⟩
    exact siteCap_subset_fluidStage (L := L) (p := p) (positive := positive) (Nat.lt_succ_self _) hv

private theorem childOldFluid_subset_parentCap (G : L.Geometry p positive)
    (w : R.Address) (a : Eligible w) :
    siteOldFluid (siteAt (L := L) (childAt w a)) ⊆ siteCap p positive (siteAt (L := L) w) := by
  have h : siteCap p positive (siteAt (L := L) w) ∩ L.window (childAt w a) =
      siteOldFluid (siteAt (L := L) (childAt w a)) := by
    let v := childAt w a
    have hne : v ≠ R.root := by
      intro h
      have h' : w.val ++ [a.val] = [] := congrArg Subtype.val h
      simp at h'
    have hn := G.facetIncidence.flatInsideParent (R.index v) (R.index_pos hne)
    have he : L.numbered.parent (R.index v) = R.index w := by
      simp [Layout.numbered, v, childAt]
    rw [he] at hn
    exact hn
  rw [← h]
  exact inter_subset_left

private theorem finite_child_radius (w : R.Address) (ε : ℝ) (hε : 0 < ε) :
    {a : Eligible w | ε ≤ octadicScale
      (siteAt (L := L) (childAt w a)).placement.exponent}.Finite := by
  obtain ⟨N, hN⟩ := small_octadic_scale ε hε
  refine (R.finite_addresses_bounded_level N).of_injOn (f := childAt w) ?_ ?_
  · intro a ha
    have h : (siteAt (L := L) (childAt w a)).placement.exponent ≤ N := by
      by_contra h
      exact (not_lt_of_ge ha) (hN _ (by omega))
    change level (childAt w a).val ≤ N
    rwa [← (L.site_metrics (childAt w a)).1]
  · intro a _ b _ hab
    apply Subtype.ext
    have he : w.val ++ [a.val] = w.val ++ [b.val] := congrArg Subtype.val hab
    simpa using he

private theorem closure_childSets_subset (G : L.Geometry p positive) (w : R.Address)
    {A : Eligible w → Set (Ambient 3)} (hA : ∀ a, A a ⊆ L.window (childAt w a)) :
    closure (⋃ a, A a) ⊆ closure (siteCap p positive (siteAt (L := L) w)) ∪
      ⋃ a, closure (A a) := by
  apply closure_iUnion_subset_of_small_radius isClosed_closure
    (c := fun a => (siteAt (L := L) (childAt w a)).placement.center)
    (r := fun a => octadicScale (siteAt (L := L) (childAt w a)).placement.exponent)
  · intro a
    let s := siteAt (L := L) (childAt w a)
    apply closure_mono (childOldFluid_subset_parentCap G w a)
    change s.placement.center ∈ closure (s.placement.chart '' oldFluid)
    rw [← s.placement.chart.image_closure]
    refine ⟨0, zero_mem_closure_oldFluid, ?_⟩
    change s.placement.place 0 = s.placement.center
    simp [OctadicPlacement.place]
  · exact finite_child_radius (L := L) w
  · exact fun a => (hA a).trans (placement_center_mem_ball _)

private theorem branch_wall (G : L.Geometry p positive)
    (hcap : ∀ w, closure (siteCap p positive (siteAt (L := L) w)) \ L.window w ⊆
      closure (siteOldFluid (siteAt (L := L) w)))
    (hchild : ∀ w a, closure (L.window (childAt w a)) \ L.window w ⊆
      closure (siteOldFluid (siteAt (L := L) w))) (w : R.Address) :
    closure (branch (L := L) (p := p) (positive := positive) w) \ L.window w ⊆
      closure (siteOldFluid (siteAt (L := L) w)) := by
  rintro x ⟨hx, hw⟩
  rw [branch_eq w, closure_union] at hx
  rcases hx with hx | hx
  · exact hcap w ⟨hx, hw⟩
  · have ht : x ∈ closure (⋃ a : Eligible w, L.window (childAt w a)) :=
      closure_mono (iUnion_mono fun a => branch_subset_window G (childAt w a)) hx
    rcases closure_childSets_subset G w (fun _ => subset_rfl) ht with hx | hx
    · exact hcap w ⟨hx, hw⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact hchild w a ⟨ha, hw⟩

/-- The residual frontier inside a site window lies on that site's graph
if each altered cap stays off its own wall and each child window meets
the parent wall only in the closure of the parent old fluid. -/
theorem frontier_graft_outside_children (G : L.Geometry p positive)
    (hcap : ∀ w, closure (siteCap p positive (L.numbered.site (R.index w))) \ L.window w ⊆
      closure (siteOldFluid (L.numbered.site (R.index w))))
    (hchild : ∀ (w : R.Address) (a : Label count) (ha : R.allowed w.val a),
      closure (L.window (R.extend w ha)) \ L.window w ⊆
      closure (siteOldFluid (L.numbered.site (R.index w))))
    (w : R.Address) {x : Ambient 3}
    (hx : x ∈ frontier (horizontalRoot (graft p positive L.numbered.site)))
    (hw : x ∈ L.window w)
    (hout : ∀ (a : Label count) (ha : R.allowed w.val a), x ∉ L.window (R.extend w ha)) :
    x ∈ (L.numbered.site (R.index w)).placement.chart ''
      {z | z ∈ horizontalPyramid ∧
        (profileAt p positive (L.numbered.site (R.index w)).generation).height (dropLast z) = z.ofLp 2} := by
  let s := siteAt (L := L) w
  have hopen : IsOpen (L.window w) := s.placement.chart.isOpenMap _ isOpen_horizontalPyramid
  have hf : x ∈ closure (branch (L := L) (p := p) (positive := positive) w) := by
    rw [← full_fluid_inter_window G w]
    exact mem_closure_inter_of_isOpen hopen hw (frontier_subset_closure hx)
  have hclose : x ∈ closure (siteCap p positive s) := by
    rw [branch_eq w, closure_union] at hf
    rcases hf with hf | hf
    · exact hf
    · rcases closure_childSets_subset G w (fun a => branch_subset_window G (childAt w a)) hf with hf | hf
      · exact hf
      · obtain ⟨a, ha⟩ := mem_iUnion.mp hf
        have hold := branch_wall G hcap (fun w a => hchild w a a.property) (childAt w a)
          ⟨ha, hout a a.property⟩
        exact closure_mono (childOldFluid_subset_parentCap G w a) hold
  have hcapNot : x ∉ siteCap p positive s := by
    intro h
    apply hx.2
    exact (siteCap_open p positive s).subset_interior_iff.mpr
      (by
        intro y hy
        rw [← fluidStage_union]
        exact mem_iUnion.mpr ⟨R.index w+1, siteCap_subset_fluidStage (L := L)
          (Nat.lt_succ_self (R.index w)) hy⟩) h
  obtain ⟨z, hz, rfl⟩ := hw
  have hzc : z ∈ closure (graphCap (profileAt p positive s.generation)) := by
    change s.placement.chart z ∈ closure (s.placement.chart '' graphCap _) at hclose
    rw [← s.placement.chart.image_closure] at hclose
    obtain ⟨u, hu, he⟩ := hclose
    exact s.placement.chart.injective he ▸ hu
  have hzup : z.ofLp 2 ≤ (profileAt p positive s.generation).height (dropLast z) :=
    le_of_not_gt (fun h => hcapNot ⟨z, ⟨hz, h⟩, rfl⟩)
  exact ⟨z, ⟨hz, (closure_graphCap_height _ hzc).antisymm hzup⟩, rfl⟩

end Layout

private theorem closed_wall_inequality (j : Fin 2) (b d : ℝ) :
    IsClosed {x : Ambient 3 | |x.ofLp 2| + d ≤ b * (1 / 2 - |x.ofLp j.castSucc|)} :=
  isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs.add continuous_const)
    (continuous_const.mul (continuous_const.sub
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs))

private theorem flat_center_strict_margin {q : Square} (hq : q ∈ flatCatalog) (j : Fin 2) :
    |(squareCenter flatVertex q).ofLp j| + octadicScale q.level / 2 < 1 / 2 := by
  let u : Ambient 2 := WithLp.toLp 2 (fun i => upper flatVertex q i)
  have hu : u ∈ closedSquare flatVertex q := by
    intro i
    change lower flatVertex q i ≤ upper flatVertex q i ∧ upper flatVertex q i ≤ upper flatVertex q i
    rw [upper_eq_lower_add_width]
    exact ⟨le_add_of_nonneg_right (octadicScale_pos _).le, le_rfl⟩
  have hq' : Maximal flatVertex flatInterior q := hq
  have hlo := ((flatInterior_iff _).mp (hq'.1.subset (lowerCorner_mem flatVertex q)) j).1
  have hhi := ((flatInterior_iff _).mp (hq'.1.subset hu) j).2
  change -(1 / 2 : ℝ) < lower flatVertex q j at hlo
  change upper flatVertex q j < (1 / 2 : ℝ) at hhi
  rw [upper_eq_lower_add_width] at hhi
  change |lower flatVertex q j + octadicScale q.level / 2| + octadicScale q.level / 2 < 1 / 2
  apply lt_sub_iff_add_lt.mp
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem closure_flatWindow_subset {q : Square} (hq : q ∈ flatCatalog) :
    closure (flatWindow q) ⊆ horizontalPyramid := by
  intro z hz j
  let placement := intrinsicPlacement flatVertex q
  let c := squareCenter flatVertex q
  let w := octadicScale q.level
  let d := (1 / 5 : ℝ) * (1 / 2 - (|c.ofLp j| + w / 2))
  have hd : 0 < d := mul_pos (by norm_num) (sub_pos.mpr (flat_center_strict_margin hq j))
  have hbound : ∀ x ∈ flatWindow q, |x.ofLp 2| + d ≤ (1 / 5 : ℝ) * (1 / 2 - |x.ofLp j.castSucc|) := by
    rintro _ ⟨x, hx, rfl⟩
    have hcoord : (placement.chart x).ofLp j.castSucc = c.ofLp j + w * x.ofLp j.castSucc := by
      change (planeEmbed c).ofLp j.castSucc + w * x.ofLp j.castSucc = _
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) c.ofLp 0 j.castSucc + w * x.ofLp j.castSucc = _
      rw [Fin.snoc_castSucc]
    have hheight : (placement.chart x).ofLp 2 = w * x.ofLp 2 := by
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) c.ofLp 0 (Fin.last 2) + w * x.ofLp 2 = _
      rw [Fin.snoc_last, zero_add]
    have hw : 0 < w := octadicScale_pos _
    have htri := abs_add_le (c.ofLp j) (w * x.ofLp j.castSucc)
    rw [abs_mul, abs_of_pos hw] at htri
    have htest : |x.ofLp 2| < (1 / 5 : ℝ) * (1 / 2 - |x.ofLp j.castSucc|) := hx j
    have hscaled := mul_lt_mul_of_pos_left htest hw
    change |(placement.chart x).ofLp 2| + d ≤ (1 / 5 : ℝ) *
      (1 / 2 - |(placement.chart x).ofLp j.castSucc|)
    rw [hcoord, hheight, abs_mul, abs_of_pos hw]
    dsimp only [d]
    nlinarith only [htri, hscaled]
  have hclosed := closure_minimal (t := {x : Ambient 3 |
    |x.ofLp 2| + d ≤ (1 / 5 : ℝ) * (1 / 2 - |x.ofLp j.castSucc|)}) hbound
    (closed_wall_inequality j (1 / 5) d) hz
  change |z.ofLp 2| + d ≤ (1 / 5 : ℝ) * (1 / 2 - |z.ofLp j.castSucc|) at hclosed
  change |z.ofLp 2| < (1 / 5 : ℝ) * (1 / 2 - |z.ofLp j.castSucc|)
  linarith only [hd, hclosed]

private theorem closure_highWindow_wall {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (i : FacetIndex) {q : Square} (hq : q ∈ OrientedFacetWindows.catalog (roundedNodeHeight t) i) :
    closure (OrientedFacetWindows.window (roundedNodeHeight t) i q) \ horizontalPyramid ⊆
      closure oldFluid := by
  let h := roundedNodeHeight t
  have hdepth := OrientedFacetWindows.rounded_central_depth t B.depth B.nonpos
  have hhalf (z : Ambient 3) (hz : z ∈ OrientedFacetWindows.window h i q) (j : Fin 2) :
      |z.ofLp 2| < (Certificate.b : ℝ) * (1 / 2 - |z.ofLp j.castSucc|) := by
    rcases i with i | i
    · exact OrientedFacetWindows.central_window_half_pyramid h i hq (B.centralSlope i) (hdepth i) hz j
    · exact OrientedFacetWindows.ring_window_half_pyramid h i hq hz j
  rintro z ⟨hz, hnot⟩
  apply closure_pyramid_nonnegative_subset_oldFluid
  refine ⟨closure_mono (OrientedFacetWindows.window_subset_parent_pyramid h i hq B.centralSlope hdepth) hz, ?_⟩
  change 0 ≤ z.ofLp 2
  by_contra hneg
  apply hnot
  intro j
  have hclosed := closure_minimal (t := {x : Ambient 3 |
    |x.ofLp 2| + 0 ≤ (Certificate.b : ℝ) * (1 / 2 - |x.ofLp j.castSucc|)})
    (fun x hx => show |x.ofLp 2| + 0 ≤ _ by simpa only [add_zero] using (hhalf x hx j).le)
    (closed_wall_inequality j Certificate.b 0) hz
  change |z.ofLp 2| + 0 ≤ (Certificate.b : ℝ) * (1 / 2 - |z.ofLp j.castSucc|) at hclosed
  rw [show (Certificate.b : ℝ) = 1 / 10 by norm_num [Certificate.b]] at hclosed
  change |z.ofLp 2| < (1 / 5 : ℝ) * (1 / 2 - |z.ofLp j.castSucc|)
  have hpos := abs_pos.mpr (ne_of_lt (lt_of_not_ge hneg))
  linarith only [hclosed, hpos]

private theorem closure_markWindow_wall {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    {m : Mark} (hm : m.admitted (roundedNodeHeight t)) :
    closure ((m.placement (roundedNodeHeight t)).chart '' horizontalPyramid) \ horizontalPyramid ⊆
      closure oldFluid := by
  rcases m with q | ⟨i, q⟩
  · rintro z ⟨hz, hnot⟩
    exact (hnot (closure_flatWindow_subset hm hz)).elim
  · change closure ((OrientedFacetWindows.windowPlacement (roundedNodeHeight t) i q).chart ''
      horizontalPyramid) \ horizontalPyramid ⊆ closure oldFluid
    rw [← OrientedFacetWindows.window_eq_placement_image]
    exact closure_highWindow_wall B i hm

private theorem closure_mixed_cap_wall {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ) :
    closure (graphCap (profileAt p (positiveProfile B) n)) \ horizontalPyramid ⊆ closure oldFluid := by
  have he : graphCap (profileAt p (positiveProfile B) n) =
      oldFluid ∪ (graphCap (profileAt p (positiveProfile B) n) \ oldFluid) :=
    (union_sdiff_cancel (oldFluid_subset_graphCap _)).symm
  rintro z ⟨hz, hnot⟩
  rw [he, closure_union] at hz
  rcases hz with hz | hz
  · exact hz
  · obtain ⟨x, hx, hzx⟩ := Metric.mem_closure_iff.mp hz (1 / 25) (by norm_num)
    exact (hnot (MixedPhaseGeometry.altered_strip_wall B p n hx hzx)).elim

/-- Every frontier point of the mixed physical graft that stays in a
parent window and misses all of its immediate child windows is on the
parent's installed graph. -/
theorem mixed_frontier_outside_children {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (w : (rules (roundedNodeHeight t) p).Address) {x : Ambient 3}
    (hx : x ∈ frontier (horizontalRoot (mixedGraft B p)))
    (hw : x ∈ (layout (roundedNodeHeight t) p).window w)
    (hout : ∀ (a : Label (count (roundedNodeHeight t))) (ha : allowed (roundedNodeHeight t) p w.val a),
      x ∉ (layout (roundedNodeHeight t) p).window ((rules (roundedNodeHeight t) p).extend w ha)) :
    x ∈ (wordPlacement (roundedNodeHeight t) w.val).chart ''
      {z | z ∈ horizontalPyramid ∧
        (profileAt p (positiveProfile B) w.val.length).height (dropLast z) = z.ofLp 2} := by
  let h := roundedNodeHeight t
  let R := rules h p
  let L := layout h p
  have hcap (v : R.Address) : closure (siteCap p (positiveProfile B) (L.numbered.site (R.index v))) \
      L.window v ⊆ closure (siteOldFluid (L.numbered.site (R.index v))) := by
    let s := L.numbered.site (R.index v)
    change closure (s.placement.chart '' graphCap (profileAt p (positiveProfile B) s.generation)) \
      s.placement.chart '' horizontalPyramid ⊆ closure (s.placement.chart '' oldFluid)
    rw [← s.placement.chart.image_closure, ← s.placement.chart.image_closure,
      ← image_sdiff s.placement.chart.injective]
    exact image_mono (closure_mixed_cap_wall B p s.generation)
  have hchild (v : R.Address) (a : Label (count h)) (ha : R.allowed v.val a) :
      closure (L.window (R.extend v ha)) \ L.window v ⊆
        closure (siteOldFluid (L.numbered.site (R.index v))) := by
    let s := L.numbered.site (R.index v)
    rw [L.window_extend]
    change closure (s.placement.chart '' ((mark h a).placement h).chart '' horizontalPyramid) \
      s.placement.chart '' horizontalPyramid ⊆ closure (s.placement.chart '' oldFluid)
    rw [← s.placement.chart.image_closure, ← s.placement.chart.image_closure,
      ← image_sdiff s.placement.chart.injective]
    exact image_mono (closure_markWindow_wall B (mark_admitted h a))
  have hx' := frontier_graft_outside_children (geometry B p) hcap hchild w hx hw hout
  rw [sitePlacement_eq_wordPlacement h p w, (L.site_metrics w).2] at hx'
  exact hx'

end ABG4.ChildCoverageGeometry
