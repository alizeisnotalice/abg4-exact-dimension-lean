module

public import ABG4.MixedPhaseGeometry

@[expose] public section
namespace ABG4.MixedPrefixGeometry
open Set Metric Harmonic OrganizedSites PhysicalStage PhysicalMixedLayout RoundedGenerator SixFaces

/-- The alphabet of genuine physical children stays fixed under a shift
of the generation counter. Only the choice of low or high mark shifts. -/
def suffixAllowed (h : NodeIndex → ℝ) (p : ℝ) (start : ℕ)
    (w : Word (count h)) (a : Label (count h)) : Prop :=
  (mark h a).high ↔ highLabel p (start+w.length)

def suffixRules (h : NodeIndex → ℝ) (p : ℝ) (start : ℕ) : Rules (count h) where
  allowed := suffixAllowed h p start
  noTerminal := by
    intro w _
    by_cases hp : highLabel p (start+w.length)
    · let i : FacetIndex := .inr (0,false)
      obtain ⟨q,hq⟩ := OrientedFacetWindows.catalog_nonempty h i
      obtain ⟨a,ha⟩ := mark_exists h (m := .inr (i,q)) hq
      refine ⟨a,?_⟩
      rw [suffixAllowed,ha]
      exact ⟨fun _ => hp,fun _ => trivial⟩
    · obtain ⟨q,hq⟩ := flatCatalog_nonempty
      obtain ⟨a,ha⟩ := mark_exists h (m := .inl q) hq
      refine ⟨a,?_⟩
      rw [suffixAllowed,ha]
      exact ⟨False.elim,hp⟩

noncomputable def suffixLayout (h : NodeIndex → ℝ) (p : ℝ) (start : ℕ) : Layout (suffixRules h p start) where
  childChart _ a := (mark h a).placement h
  exponent _ a := ((mark h a).placement_level h).trans (mark_level h a)

theorem suffixPlacement_eq_wordPlacement (h : NodeIndex → ℝ) (p : ℝ) (start : ℕ)
    (w : (suffixRules h p start).Address) :
    ((suffixLayout h p start).numbered.site ((suffixRules h p start).index w)).placement =
      wordPlacement h w.val := by
  let R := suffixRules h p start
  let L := suffixLayout h p start
  rcases w with ⟨w,hw⟩
  induction hw with
  | root =>
    have hindex : R.index R.root = 0 := by rw [← R.enumeration_zero,R.index_enumeration]
    change (L.numbered.site (R.index R.root)).placement = wordPlacement h []
    rw [hindex,L.numbered.site_zero]
    rfl
  | @child w a hw ha ih =>
    let parent : R.Address := ⟨w,hw⟩
    change (L.numbered.site (R.index (R.extend parent ha))).placement = wordPlacement h (w ++ [a])
    rw [L.numbered_site_extend parent ha,wordPlacement_extend]
    change (L.numbered.site (R.index parent)).placement.child ((mark h a).placement h) =
      (wordPlacement h w).child ((mark h a).placement h)
    rw [ih]

/-- Appending to a valid prefix is equivalent to validity in the actual
shifted future, with no assumption on future switches. -/
theorem append_valid_iff_suffix (h : NodeIndex → ℝ) (p : ℝ) (a : (rules h p).Address)
    (w : Word (count h)) :
    Valid (rules h p).allowed (a.val ++ w) ↔
      Valid (suffixRules h p a.val.length).allowed w := by
  induction w using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using
      (show Valid (rules h p).allowed a.val ↔ Valid (suffixRules h p a.val.length).allowed [] from
        ⟨fun _ => .root,fun _ => a.property⟩)
  | append_singleton w b ih =>
    rw [← List.append_assoc,Valid.append_singleton_iff,Valid.append_singleton_iff,ih]
    change _ ∧ ((mark h b).high ↔ highLabel p (a.val ++ w).length) ↔
      _ ∧ ((mark h b).high ↔ highLabel p (a.val.length+w.length))
    rw [List.length_append]

/-- Agreement of schedules through one finite word identifies its entire
validity test, including when the reference is a constant symbol. -/
theorem suffix_valid_iff_matching (h : NodeIndex → ℝ) {p q : ℝ} {start : ℕ}
    (w : Word (count h)) (hmatch : ∀ i < w.length, highLabel p (start+i) ↔ highLabel q i) :
    Valid (suffixRules h p start).allowed w ↔ Valid (rules h q).allowed w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => .root,fun _ => .root⟩
  | append_singleton w b ih =>
    have hw : ∀ i < w.length, highLabel p (start+i) ↔ highLabel q i := by
      intro i hi
      apply hmatch i
      simpa using hi.trans (Nat.lt_succ_self w.length)
    have hb := hmatch w.length (by simp)
    rw [Valid.append_singleton_iff,Valid.append_singleton_iff,ih hw]
    change _ ∧ ((mark h b).high ↔ highLabel p (start+w.length)) ↔
      _ ∧ ((mark h b).high ↔ highLabel q w.length)
    rw [hb]

theorem chart_append_apply (h : NodeIndex → ℝ) (u v : Word (count h)) (x : Ambient 3) :
    (wordPlacement h (u ++ v)).chart x =
      (wordPlacement h u).chart ((wordPlacement h v).chart x) := by
  induction v using List.reverseRecOn generalizing x with
  | nil =>
    rw [List.append_nil]
    change (wordPlacement h u).chart x = (wordPlacement h u).chart (OctadicPlacement.unit.chart x)
    rw [OctadicPlacement.unit_chart_apply]
  | append_singleton v b ih =>
    rw [← List.append_assoc,wordPlacement_extend,wordPlacement_extend]
    change ((wordPlacement h (u ++ v)).child ((mark h b).placement h)).place x =
      (wordPlacement h u).chart (((wordPlacement h v).child ((mark h b).placement h)).place x)
    rw [OctadicPlacement.child_place,OctadicPlacement.child_place]
    exact ih (((mark h b).placement h).place x)

theorem chart_append_image (h : NodeIndex → ℝ) (u v : Word (count h)) (V : Set (Ambient 3)) :
    (wordPlacement h (u ++ v)).chart '' V =
      (wordPlacement h u).chart '' ((wordPlacement h v).chart '' V) := by
  rw [image_image]
  congr 1
  funext x
  exact chart_append_apply h u v x

noncomputable def wordWindow (h : NodeIndex → ℝ) (w : Word (count h)) : Set (Ambient 3) :=
  (wordPlacement h w).chart '' horizontalPyramid

theorem originalWindow_eq_wordWindow (h : NodeIndex → ℝ) (p : ℝ) (a : (rules h p).Address) :
    (layout h p).window a = wordWindow h a.val := by
  change ((layout h p).numbered.site ((rules h p).index a)).placement.chart '' horizontalPyramid = _
  rw [sitePlacement_eq_wordPlacement]
  rfl

theorem suffixWindow_eq_wordWindow (h : NodeIndex → ℝ) (p : ℝ) (start : ℕ)
    (a : (suffixRules h p start).Address) : (suffixLayout h p start).window a = wordWindow h a.val := by
  change ((suffixLayout h p start).numbered.site ((suffixRules h p start).index a)).placement.chart ''
    horizontalPyramid = _
  rw [suffixPlacement_eq_wordPlacement]
  rfl

/-- Every descendant window pulls back exactly to the corresponding
window of the true shifted root. -/
theorem descendant_window_eq_suffix (h : NodeIndex → ℝ) (p : ℝ) (a v : (rules h p).Address)
    (hp : a.val <+: v.val) :
    ∃ w : (suffixRules h p a.val.length).Address,
      w.val = v.val.drop a.val.length ∧
      (wordPlacement h a.val).chart.symm '' (layout h p).window v =
        (suffixLayout h p a.val.length).window w := by
  obtain ⟨u,hu⟩ := hp
  let w : (suffixRules h p a.val.length).Address :=
    ⟨u,(append_valid_iff_suffix h p a u).mp (hu.symm ▸ v.property)⟩
  refine ⟨w,?_ ,?_⟩
  · change u = v.val.drop a.val.length
    rw [← hu,List.drop_left]
  · rw [originalWindow_eq_wordWindow,suffixWindow_eq_wordWindow]
    change (wordPlacement h a.val).chart.symm '' ((wordPlacement h v.val).chart '' horizontalPyramid) =
      (wordPlacement h u).chart '' horizontalPyramid
    rw [← hu,chart_append_image,image_image]
    simp only [Homeomorph.symm_apply_apply,image_id']

/-- A matching finite homogeneous run identifies the same descendant
chart in the reference catalog. The ambient root need not match after
the end of the run. -/
theorem descendant_window_eq_reference (h : NodeIndex → ℝ) {p q : ℝ} (a v : (rules h p).Address)
    (hp : a.val <+: v.val)
    (hmatch : ∀ i < (v.val.drop a.val.length).length, highLabel p (a.val.length+i) ↔ highLabel q i) :
    ∃ w : (rules h q).Address, w.val = v.val.drop a.val.length ∧
      (wordPlacement h a.val).chart.symm '' (layout h p).window v = (layout h q).window w := by
  obtain ⟨s,hs,hwin⟩ := descendant_window_eq_suffix h p a v hp
  have hvalid := (suffix_valid_iff_matching h s.val (by rw [hs]; exact hmatch)).mp s.property
  refine ⟨⟨s.val,hvalid⟩,hs,?_⟩
  rw [hwin,suffixWindow_eq_wordWindow,originalWindow_eq_wordWindow]

noncomputable def addressCap {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ)
    (w : Word (count (roundedNodeHeight t))) : Set (Ambient 3) :=
  (wordPlacement (roundedNodeHeight t) w).chart '' graphCap (profileAt p (positiveProfile B) (start+w.length))

noncomputable def suffixGraft {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    Set (Ambient 3) :=
  ⋃ w : (suffixRules (roundedNodeHeight t) p start).Address, addressCap B p start w.val

noncomputable def suffixRoot {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    Set (Ambient 3) := horizontalRoot (suffixGraft B p start)

noncomputable def prefixChart {t : Ambient 2 → ℝ} (p : ℝ) (a : (rules (roundedNodeHeight t) p).Address) :
    Ambient 3 ≃ₜ Ambient 3 := (wordPlacement (roundedNodeHeight t) a.val).chart

theorem prefixChart_numbered {t : Ambient 2 → ℝ} (p : ℝ) (a : (rules (roundedNodeHeight t) p).Address) :
    prefixChart p a = ((tree t p).site ((rules (roundedNodeHeight t) p).index a)).placement.chart := by
  change (wordPlacement (roundedNodeHeight t) a.val).chart =
    ((layout (roundedNodeHeight t) p).numbered.site ((rules (roundedNodeHeight t) p).index a)).placement.chart
  rw [sitePlacement_eq_wordPlacement]

theorem prefixChart_dist {t : Ambient 2 → ℝ} (p : ℝ) (a : (rules (roundedNodeHeight t) p).Address)
    (x y : Ambient 3) :
    dist (prefixChart p a x) (prefixChart p a y) =
      octadicScale ((wordPlacement (roundedNodeHeight t) a.val).exponent)*dist x y :=
  (wordPlacement (roundedNodeHeight t) a.val).dist_place x y

theorem prefix_image_suffix_cap {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) (w : Word (count (roundedNodeHeight t))) :
    prefixChart p a '' addressCap B p a.val.length w = addressCap B p 0 (a.val ++ w) := by
  rw [addressCap,addressCap,List.length_append,Nat.zero_add,chart_append_image]
  rfl

private theorem addressCap_original_site {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    addressCap B p 0 a.val = siteCap p (positiveProfile B)
      ((tree t p).site ((rules (roundedNodeHeight t) p).index a)) := by
  have hp := sitePlacement_eq_wordPlacement (roundedNodeHeight t) p a
  have hg := ((layout (roundedNodeHeight t) p).site_metrics a).2
  change ((tree t p).site ((rules (roundedNodeHeight t) p).index a)).placement = _ at hp
  change ((tree t p).site ((rules (roundedNodeHeight t) p).index a)).generation = _ at hg
  rw [addressCap,siteCap,hp,hg,Nat.zero_add]

theorem suffixGraft_open {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    IsOpen (suffixGraft B p start) :=
  isOpen_iUnion (fun w => (wordPlacement (roundedNodeHeight t) w.val).chart.isOpenMap _
    (graphCap_open (profileAt p (positiveProfile B) (start+w.val.length))))

theorem suffixRoot_open {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    IsOpen (suffixRoot B p start) := by
  have hu := fluidStage_open p (positiveProfile B) (tree t p).site 0
  rw [fluidStage_zero] at hu
  exact hu.union (suffixGraft_open B p start)

theorem prefix_upper_oldFluid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) (z : Ambient 3) (hz : z ∈ horizontalPyramid) :
    prefixChart p a z ∈ fluidStage p (positiveProfile B) (tree t p).site
        ((rules (roundedNodeHeight t) p).index a) ↔ z ∈ upperHalfSpace 2 := by
  let R := rules (roundedNodeHeight t) p
  let s := (tree t p).site (R.index a)
  have he := actual_stage_flat B p (R.index a)
  rw [prefixChart_numbered]
  have hW : s.placement.chart z ∈ siteWindow s := ⟨z,hz,rfl⟩
  refine ⟨?_,?_⟩
  · intro hz'
    have ho : s.placement.chart z ∈ siteOldFluid s := he ▸ ⟨hz',hW⟩
    obtain ⟨v,hv,hv'⟩ := ho
    exact s.placement.chart.injective hv' ▸ hv.2
  · intro h
    have ho : s.placement.chart z ∈ siteOldFluid s := ⟨z,⟨hz,h⟩,rfl⟩
    have hs : s.placement.chart z ∈ fluidStage p (positiveProfile B) (tree t p).site
        (R.index a) ∩ siteWindow s := he.symm ▸ ho
    exact hs.1

private theorem candidate_descendant_of_meeting {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a v : (rules (roundedNodeHeight t) p).Address)
    (hindex : (rules (roundedNodeHeight t) p).index a ≤ (rules (roundedNodeHeight t) p).index v)
    {x : Ambient 3} (ha : x ∈ (layout (roundedNodeHeight t) p).window a)
    (hv : x ∈ (layout (roundedNodeHeight t) p).window v) : a.val <+: v.val := by
  let R := rules (roundedNodeHeight t) p
  by_contra h
  have hvp : ¬ v.val <+: a.val := by
    intro hp
    have hne : v.val ≠ a.val := by
      intro e
      exact h (e ▸ List.prefix_refl a.val)
    have hi : R.index v < R.index a :=
      R.index_lt_iff_key_lt.mpr (R.key_lt_of_level_lt (level_lt_of_proper_prefix hp hne))
    exact (not_lt_of_ge hindex) hi
  have hd := (geometry B p).windows.incomparable_disjoint h hvp
  exact Set.disjoint_left.mp hd ha hv

/-- The full enclosing fluid, seen inside the prefix placement, agrees
with the genuine isolated future after that prefix. Ancestors are
absorbed into the old flat fluid; incomparable sites miss the window. -/
theorem genuine_suffix_agreement {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    (prefixChart p a) ⁻¹' horizontalRoot (mixedGraft B p) ∩ horizontalPyramid =
      suffixRoot B p a.val.length ∩ horizontalPyramid := by
  let R := rules (roundedNodeHeight t) p
  let L := layout (roundedNodeHeight t) p
  let stage := fluidStage p (positiveProfile B) (tree t p).site
  have hstart : upperHalfSpace 2 ⊆ stage (R.index a) := by
    have h := fluidStage_monotone p (positiveProfile B) (tree t p).site (Nat.zero_le (R.index a))
    rw [fluidStage_zero] at h
    exact h
  have hout (j : ℕ) : stage j ⊆ horizontalRoot (mixedGraft B p) := by
    rw [MixedPhaseGeometry.eventualFluid_eq_union_stages]
    exact subset_iUnion _ j
  ext z
  constructor
  · rintro ⟨hz,hpyr⟩
    refine ⟨?_,hpyr⟩
    let x := prefixChart p a z
    have hx : x ∈ horizontalRoot (mixedGraft B p) := hz
    have hxW : x ∈ L.window a := by
      rw [originalWindow_eq_wordWindow]
      exact ⟨z,hpyr,rfl⟩
    change z ∈ upperHalfSpace 2 ∪ suffixGraft B p a.val.length
    rcases hx with hupper | hg
    · exact Or.inl ((prefix_upper_oldFluid B p a z hpyr).mp (hstart hupper))
    · rw [mixedGraft_eq_address_union] at hg
      obtain ⟨v,hv⟩ := mem_iUnion.mp hg
      have hcap : x ∈ addressCap B p 0 v.val := by simpa only [addressCap,Nat.zero_add] using hv
      by_cases hprior : R.index v < R.index a
      · have hcap' := addressCap_original_site B p v ▸ hcap
        have h1 : x ∈ stage (R.index v+1) := by
          change x ∈ fluidStage p (positiveProfile B) (tree t p).site (R.index v+1)
          rw [fluidStage_succ]
          exact Or.inr hcap'
        exact Or.inl ((prefix_upper_oldFluid B p a z hpyr).mp
          (fluidStage_monotone p (positiveProfile B) (tree t p).site (Nat.succ_le_of_lt hprior) h1))
      · have hcap' : x ∈ siteCap p (positiveProfile B) ((tree t p).site (R.index v)) :=
          addressCap_original_site B p v ▸ hcap
        have hvW : x ∈ L.window v := siteCap_subset_window _ _ _ hcap'
        obtain ⟨w,hw⟩ := candidate_descendant_of_meeting B p a v (le_of_not_gt hprior) hxW hvW
        let b : (suffixRules (roundedNodeHeight t) p a.val.length).Address :=
          ⟨w,(append_valid_iff_suffix _ _ _ _).mp (hw.symm ▸ v.property)⟩
        have himg : x ∈ prefixChart p a '' addressCap B p a.val.length w := by
          rw [prefix_image_suffix_cap,hw]
          exact hcap
        obtain ⟨y,hy,he⟩ := himg
        exact Or.inr (mem_iUnion.mpr ⟨b,(prefixChart p a).injective he ▸ hy⟩)
  · rintro ⟨hz,hpyr⟩
    refine ⟨?_,hpyr⟩
    change prefixChart p a z ∈ horizontalRoot (mixedGraft B p)
    rcases hz with hupper | hgraft
    · exact hout _ ((prefix_upper_oldFluid B p a z hpyr).mpr hupper)
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hgraft
      let v : R.Address := ⟨a.val ++ w.val,(append_valid_iff_suffix _ _ _ _).mpr w.property⟩
      have hx : prefixChart p a z ∈ addressCap B p 0 v.val := by
        change prefixChart p a z ∈ addressCap B p 0 (a.val ++ w.val)
        rw [← prefix_image_suffix_cap]
        exact ⟨z,hw,rfl⟩
      apply Or.inr
      rw [mixedGraft_eq_address_union]
      exact mem_iUnion.mpr ⟨v, by simpa only [addressCap,Nat.zero_add] using hx⟩

/-- Horizontal projection of a retained boundary center, with its
height inside the thin pyramid. This is the only geometric clearance
needed to fit the enlarged return window. -/
def RetainedProjection (x : Ambient 3) (s : ℝ) : Prop :=
  ∀ j : Fin 2, s ≤ 1/2-|x.ofLp j.castSucc| ∧
    |x.ofLp 2| ≤ (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|)

private theorem coord_dist_le (x y : Ambient 3) (j : Fin 3) : |x.ofLp j-y.ofLp j| ≤ dist x y := by
  simpa only [dist_eq_norm,WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) j

noncomputable def retainedRadius (s Λ : ℝ) : ℝ := s/(12*(Λ+1))

theorem retainedProjection_ball {x : Ambient 3} {s Λ : ℝ} (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hx : RetainedProjection x s) :
    0 < retainedRadius s Λ ∧ ball x (Λ*retainedRadius s Λ) ⊆ horizontalPyramid := by
  have hp : 0 < 12*(Λ+1) := by positivity
  refine ⟨div_pos hs hp,?_⟩
  intro y hy j
  have hdist := mem_ball.mp hy
  have hl : Λ*retainedRadius s Λ ≤ s/12 := by
    rw [retainedRadius,← mul_div_assoc,div_le_iff₀ hp]
    nlinarith only [hs]
  have hd (i : Fin 3) : |y.ofLp i| ≤ |x.ofLp i|+dist y x := by
    refine (show |y.ofLp i| ≤ |y.ofLp i-x.ofLp i|+|x.ofLp i| by
      simpa only [sub_add_cancel] using abs_add_le (y.ofLp i-x.ofLp i) (x.ofLp i)).trans ?_
    linarith only [coord_dist_le y x i]
  have ⟨hclear,hheight⟩ := hx j
  change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|)
  linarith only [hd 2,hd j.castSucc,hclear,hheight,hdist,hl]

noncomputable def prefixScale {t : Ambient 2 → ℝ} (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) : ℝ :=
  octadicScale (wordPlacement (roundedNodeHeight t) a.val).exponent

theorem prefixScale_pos {t : Ambient 2 → ℝ} (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) : 0 < prefixScale p a := octadicScale_pos _

theorem prefixChart_preimage_ball {t : Ambient 2 → ℝ} (p : ℝ) (a : (rules (roundedNodeHeight t) p).Address)
    (x : Ambient 3) (r : ℝ) :
    (prefixChart p a) ⁻¹' Metric.ball (prefixChart p a x) (prefixScale p a*r) = Metric.ball x r := by
  ext y
  change dist (prefixChart p a y) (prefixChart p a x) < prefixScale p a*r ↔ dist y x < r
  rw [prefixChart_dist]
  exact mul_lt_mul_iff_of_pos_left (prefixScale_pos p a)

/-- Fully enlarged return windows over a retained point belong to the
two actual domains in exactly the same local coordinates. -/
theorem genuine_return_window {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) {x : Ambient 3}
    (hx : x ∈ frontier (suffixRoot B p a.val.length)) {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ horizontalPyramid) :
    prefixChart p a x ∈ frontier (horizontalRoot (mixedGraft B p)) ∧
      (prefixChart p a) ⁻¹' (horizontalRoot (mixedGraft B p) ∩
        ball (prefixChart p a x) (prefixScale p a*r)) = suffixRoot B p a.val.length ∩ ball x r := by
  let e := prefixChart p a
  let D := horizontalRoot (mixedGraft B p)
  let U := suffixRoot B p a.val.length
  have hs := genuine_suffix_agreement B p a
  constructor
  · have hfront : frontier (e ⁻¹' D) ∩ horizontalPyramid = frontier U ∩ horizontalPyramid := by
      rw [← frontier_inter_open_inter (s := e ⁻¹' D) isOpen_horizontalPyramid,
        show e ⁻¹' D ∩ horizontalPyramid = U ∩ horizontalPyramid from hs,
        frontier_inter_open_inter isOpen_horizontalPyramid]
    have hx' : x ∈ frontier (e ⁻¹' D) := ((hfront.symm ▸ ⟨hx,hball (mem_ball_self hr)⟩) :
      x ∈ frontier (e ⁻¹' D) ∩ horizontalPyramid).1
    rwa [← e.preimage_frontier] at hx'
  · rw [preimage_inter,prefixChart_preimage_ball]
    rw [← inter_eq_right.mpr hball,← inter_assoc,hs,inter_assoc,inter_eq_right.mpr hball]

/-- At the retained scale one can use a single local fluid ball for both
domains. The inner ball has radius exactly one sixty-fourth of the
unscaled return-window radius; the enclosing radius scales physically. -/
theorem genuine_common_fluid_ball {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : MixedPhaseGeometry.ProfileSlope B p)
    (a : (rules (roundedNodeHeight t) p).Address) {x : Ambient 3}
    (hx : x ∈ frontier (suffixRoot B p a.val.length)) {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ horizontalPyramid) :
    ∃ v ∈ ball x (r/8), ball v (r/64) ⊆ suffixRoot B p a.val.length ∩ ball x (r/8) ∧
      ball (prefixChart p a v) (prefixScale p a*(r/64)) ⊆
        horizontalRoot (mixedGraft B p) ∩ ball (prefixChart p a x) (prefixScale p a*(r/8)) := by
  let e := prefixChart p a
  let w := prefixScale p a
  let D := horizontalRoot (mixedGraft B p)
  let U := suffixRoot B p a.val.length
  have hw : 0 < w := prefixScale_pos p a
  have hR : 0 < w*(r/8) := by positivity
  have hR' : 0 < r/8 := by positivity
  have hsmall : ball x (r/8) ⊆ horizontalPyramid := (ball_subset_ball (by linarith only [hr])).trans hball
  have hlocal := genuine_return_window B p a hx hR' hsmall
  obtain ⟨M⟩ := MixedPhaseGeometry.limiting_bilateral_graph B p hLip hlocal.1 hR
  obtain ⟨u,_,hu,_⟩ := M.corkscrews (mixedGraft_topology B p).2.2.2.1 hlocal.1 hR
  let v := e.symm u
  have huv : e v = u := e.apply_symm_apply u
  have hfluid : ball (e v) (w*(r/64)) ⊆ D ∩ ball (e x) (w*(r/8)) := by
    rw [huv,show w*(r/64) = (w*(r/8))/8 by ring]
    exact hu
  have hpreV : e ⁻¹' ball (e v) (w*(r/64)) = ball v (r/64) := prefixChart_preimage_ball p a v (r/64)
  have hV := preimage_mono (f := e) hfluid
  rw [hpreV,hlocal.2] at hV
  have hpos : 0 < r/64 := by positivity
  exact ⟨v,(hV (mem_ball_self hpos)).2,hV,hfluid⟩

theorem retained_common_fluid_ball {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : MixedPhaseGeometry.ProfileSlope B p)
    (a : (rules (roundedNodeHeight t) p).Address) {x : Ambient 3}
    (hx : x ∈ frontier (suffixRoot B p a.val.length)) {s Λ : ℝ} (hs : 0 < s) (hΛ : 1 ≤ Λ)
    (hproj : RetainedProjection x s) :
    let r := retainedRadius s Λ
    ∃ v ∈ ball x (r/8), ball v (r/64) ⊆ suffixRoot B p a.val.length ∩ ball x (r/8) ∧
      ball (prefixChart p a v) (prefixScale p a*(r/64)) ⊆
        horizontalRoot (mixedGraft B p) ∩ ball (prefixChart p a x) (prefixScale p a*(r/8)) := by
  obtain ⟨hr,hball⟩ := retainedProjection_ball hs (zero_le_one.trans hΛ) hproj
  exact genuine_common_fluid_ball B p hLip a hx hr
    ((ball_subset_ball (by nlinarith only [hr,hΛ,mul_nonneg (sub_nonneg.mpr hΛ) hr.le])).trans hball)

private theorem exists_address_depth (h : NodeIndex → ℝ) (p : ℝ) (n : ℕ) :
    ∃ a : (rules h p).Address, a.val.length = n := by
  induction n with
  | zero => exact ⟨(rules h p).root,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := (rules h p).noTerminal a.val a.property
    exact ⟨(rules h p).extend a hb,by simp [Rules.extend,ha]⟩

theorem suffix_window_subset_pyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ)
    (w : (suffixRules (roundedNodeHeight t) p start).Address) :
    wordWindow (roundedNodeHeight t) w.val ⊆ horizontalPyramid := by
  let h := roundedNodeHeight t
  obtain ⟨a,ha⟩ := exists_address_depth h p start
  let v : (rules h p).Address := ⟨a.val ++ w.val,
    (append_valid_iff_suffix h p a w.val).mpr (ha.symm ▸ w.property)⟩
  have hv := (geometry B p).windows.nested_of_prefix (u := a) (v := v) ⟨w.val,rfl⟩
  change (layout h p).window v ⊆ (layout h p).window a at hv
  rw [originalWindow_eq_wordWindow,originalWindow_eq_wordWindow] at hv
  change (wordPlacement h (a.val ++ w.val)).chart '' horizontalPyramid ⊆
    (wordPlacement h a.val).chart '' horizontalPyramid at hv
  rw [chart_append_image] at hv
  intro x hx
  obtain ⟨y,hy,he⟩ := hv (mem_image_of_mem _ hx)
  exact (wordPlacement h a.val).chart.injective he ▸ hy

theorem suffixGraft_subset_pyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    suffixGraft B p start ⊆ horizontalPyramid := by
  intro x hx
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  apply suffix_window_subset_pyramid B p start w
  exact image_mono inter_subset_left hw

private theorem suffix_valid_tail {h : NodeIndex → ℝ} {p : ℝ} {start : ℕ}
    (a : Label (count h)) {w : Word (count h)} (hw : Valid (suffixRules h p start).allowed (a::w)) :
    Valid (suffixRules h p (start+1)).allowed w := by
  induction w using List.reverseRecOn with
  | nil => exact .root
  | append_singleton w b ih =>
    change Valid (suffixRules h p start).allowed ((a::w) ++ [b]) at hw
    obtain ⟨hw',hb⟩ := Valid.append_singleton_iff.mp hw
    refine .child (ih hw') ?_
    change (mark h b).high ↔ highLabel p (start+(a::w).length) at hb
    change (mark h b).high ↔ highLabel p (start+1+w.length)
    rw [show start+1+w.length = start+(a::w).length by simp only [List.length_cons]; omega]
    exact hb

private theorem suffix_addrCap_cons {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (start : ℕ) (a : Label (count (roundedNodeHeight t))) (w : Word (count (roundedNodeHeight t))) :
    addressCap B p start (a::w) =
      ((mark (roundedNodeHeight t) a).placement (roundedNodeHeight t)).chart ''
        addressCap B p (start+1) w := by
  let h := roundedNodeHeight t
  have he (x : Ambient 3) : (wordPlacement h [a]).chart x = ((mark h a).placement h).chart x := by
    have e : wordPlacement h [a] = (wordPlacement h []).child ((mark h a).placement h) :=
      wordPlacement_extend h [] a
    rw [e]
    change (OctadicPlacement.unit.child _).place x = _
    rw [OctadicPlacement.child_place]
    exact OctadicPlacement.unit_chart_apply _
  change (wordPlacement h ([a]++w)).chart '' graphCap
    (profileAt p (positiveProfile B) (start+(a::w).length)) = _
  rw [chart_append_image]
  have hprofile : start+(a::w).length = start+1+w.length := by simp only [List.length_cons]; omega
  rw [hprofile,addressCap]
  simp only [he]
  rfl

/-- Strict half-pyramid aperture in the parent frame. -/
def halfPyramid : Set (Ambient 3) :=
  {x | ∀ j : Fin 2, |x.ofLp 2| < (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|)}

private def stretch (x : Ambient 3) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc (dropLast x).ofLp (2*x.ofLp 2))

private theorem stretch_height (x : Ambient 3) : (stretch x).ofLp 2 = 2*x.ofLp 2 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast x).ofLp (2*x.ofLp 2) (Fin.last 2) = _
  exact Fin.snoc_last _ _

private theorem stretch_horizontal (x : Ambient 3) (j : Fin 2) :
    (stretch x).ofLp j.castSucc = x.ofLp j.castSucc := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast x).ofLp (2*x.ofLp 2) j.castSucc = _
  exact Fin.snoc_castSucc _ _ _

private theorem halfPyramid_stretch (x : Ambient 3) : x ∈ halfPyramid ↔ stretch x ∈ horizontalPyramid := by
  change (∀ j : Fin 2, |x.ofLp 2| < (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|)) ↔
    ∀ j : Fin 2, |(stretch x).ofLp 2| < (1/5:ℝ)*(1/2-|(stretch x).ofLp j.castSucc|)
  simp only [stretch_height,stretch_horizontal,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact forall_congr' fun _ => ⟨fun h => by linarith only [h],fun h => by linarith only [h]⟩

private theorem flat_chart_height (q : OctadicWhitney.Square) (x : Ambient 3) :
    ((OctadicWhitney.intrinsicPlacement flatVertex q).chart x).ofLp 2 = octadicScale q.level*x.ofLp 2 := by
  let c := OctadicWhitney.squareCenter flatVertex q
  change (planeEmbed c).ofLp 2+octadicScale q.level*x.ofLp 2 = _
  have hz : (planeEmbed c).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) c.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  rw [hz,zero_add]

private theorem stretch_flat_comm (q : OctadicWhitney.Square) (x : Ambient 3) :
    stretch ((OctadicWhitney.intrinsicPlacement flatVertex q).chart x) =
      (OctadicWhitney.intrinsicPlacement flatVertex q).chart (stretch x) := by
  apply WithLp.ofLp_injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (stretch ((OctadicWhitney.intrinsicPlacement flatVertex q).chart x)).ofLp 2 =
      ((OctadicWhitney.intrinsicPlacement flatVertex q).chart (stretch x)).ofLp 2
    rw [stretch_height,flat_chart_height,flat_chart_height,stretch_height]
    ring
  · rw [stretch_horizontal]
    change (planeEmbed (OctadicWhitney.squareCenter flatVertex q)).ofLp j.castSucc +
      octadicScale q.level*x.ofLp j.castSucc =
      (planeEmbed (OctadicWhitney.squareCenter flatVertex q)).ofLp j.castSucc +
        octadicScale q.level*(stretch x).ofLp j.castSucc
    rw [stretch_horizontal]

private theorem flat_chart_halfPyramid {q : OctadicWhitney.Square} (hq : q ∈ flatCatalog)
    {x : Ambient 3} (hx : x ∈ halfPyramid) :
    (OctadicWhitney.intrinsicPlacement flatVertex q).chart x ∈ halfPyramid := by
  rw [halfPyramid_stretch,stretch_flat_comm]
  exact flatWindow_subset_parent hq ⟨stretch x,(halfPyramid_stretch x).mp hx,rfl⟩

private theorem high_chart_halfPyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (i : FacetIndex) {q : OctadicWhitney.Square}
    (hq : q ∈ OrientedFacetWindows.catalog (roundedNodeHeight t) i) {x : Ambient 3} (hx : x ∈ horizontalPyramid) :
    (OrientedFacetWindows.windowPlacement (roundedNodeHeight t) i q).chart x ∈ halfPyramid := by
  have hw : (OrientedFacetWindows.windowPlacement (roundedNodeHeight t) i q).chart x ∈
      OrientedFacetWindows.window (roundedNodeHeight t) i q := by
    rw [OrientedFacetWindows.window_eq_placement_image]
    exact ⟨x,hx,rfl⟩
  intro j
  have hb : (Certificate.b:ℝ) = 1/10 := by norm_num [Certificate.b]
  rcases i with i | i
  · have h := OrientedFacetWindows.central_window_half_pyramid _ i hq
      (B.centralSlope i) (OrientedFacetWindows.rounded_central_depth t B.depth B.nonpos i) hw j
    rwa [hb] at h
  · have h := OrientedFacetWindows.ring_window_half_pyramid _ i hq hw j
    rwa [hb] at h

private theorem local_negative_halfPyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ)
    {x : Ambient 3} (hx : x ∈ graphCap (profileAt p (positiveProfile B) start))
    (hz : x.ofLp 2 ≤ 0) : x ∈ halfPyramid := by
  classical
  have hd := MixedPhaseGeometry.profile_depth_above_floor B p start hx.1
  have hp : (profileAt p (positiveProfile B) start).height (dropLast x) < x.ofLp 2 := hx.2
  have hhigh : highLabel p start := by
    by_contra hh
    rw [profileAt,ite_eq_right hh,CapProfile.flat_height] at hp
    exact (not_lt_of_ge hz) hp
  have hxy (j : Fin 2) : |x.ofLp j.castSucc| < (Certificate.c:ℝ) := by
    by_contra! hj
    have hout : (positiveProfile B).height (dropLast x) = 0 := by
      change (roundedProfile t B.nonpos B.support).height (dropLast x) = 0
      apply roundedProfile_height_outer
      fin_cases j
      · change (Certificate.c:ℝ) ≤ |(dropLast x).ofLp 0| at hj
        rcases le_abs'.mp hj with hl | hh
        · exact Or.inl hl
        · exact Or.inr (Or.inl hh)
      · change (Certificate.c:ℝ) ≤ |(dropLast x).ofLp 1| at hj
        rcases le_abs'.mp hj with hl | hh
        · exact Or.inr (Or.inr (Or.inl hl))
        · exact Or.inr (Or.inr (Or.inr hh))
    rw [profileAt,ite_eq_left hhigh,hout] at hp
    exact (not_lt_of_ge hz) hp
  intro j
  have hH : MixedPhaseGeometry.H₀ < (1/10:ℝ)*(1/2-(Certificate.c:ℝ)) := by
    norm_num [MixedPhaseGeometry.H₀,Certificate.eps,Certificate.c,Certificate.a,Certificate.w]
  have hxheight : |x.ofLp 2| ≤ MixedPhaseGeometry.H₀ := by
    dsimp only at hd
    rw [abs_of_nonpos hz]
    linarith only [hd.1,hp]
  change |x.ofLp 2| < (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|)
  linarith only [hH,hxheight,hxy j]

/-- Every downward alteration of the actual shifted root lies in the
strict half pyramid. A flat first mark commutes with vertical stretch;
a high first mark already places the entire tail in the half pyramid. -/
theorem suffix_graft_negative_halfPyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (start : ℕ) {x : Ambient 3} (hx : x ∈ suffixGraft B p start) (hz : x.ofLp 2 ≤ 0) :
    x ∈ halfPyramid := by
  obtain ⟨⟨w,hw⟩,hx⟩ := mem_iUnion.mp hx
  change x ∈ addressCap B p start w at hx
  induction w generalizing start x with
  | nil =>
    change x ∈ OctadicPlacement.unit.chart '' graphCap (profileAt p (positiveProfile B) (start+0)) at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [OctadicPlacement.unit_chart_apply] at hz ⊢
    exact local_negative_halfPyramid B p start hy hz
  | cons a w ih =>
    have hw' := suffix_valid_tail a hw
    rw [suffix_addrCap_cons] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hy' : y ∈ suffixGraft B p (start+1) := mem_iUnion.mpr ⟨⟨w,hw'⟩,hy⟩
    have hm := mark_admitted (roundedNodeHeight t) a
    generalize he : mark (roundedNodeHeight t) a = m at hm hz ⊢
    rcases m with q | ⟨i,q⟩
    · change ((OctadicWhitney.intrinsicPlacement flatVertex q).chart y).ofLp 2 ≤ 0 at hz
      rw [flat_chart_height] at hz
      have hyz : y.ofLp 2 ≤ 0 := nonpos_of_mul_nonpos_right hz (octadicScale_pos _)
      exact flat_chart_halfPyramid hm (ih (start+1) hy' hyz hw' hy)
    · exact high_chart_halfPyramid B i hm (suffixGraft_subset_pyramid B p _ hy')

theorem suffix_outside_pyramid {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ) :
    suffixRoot B p start \ horizontalPyramid = upperHalfSpace 2 \ horizontalPyramid := by
  ext x
  constructor
  · rintro ⟨hD,hP⟩
    exact ⟨hD.resolve_right (fun h => hP (suffixGraft_subset_pyramid B p start h)),hP⟩
  · exact fun h => ⟨Or.inl h.1,h.2⟩

private theorem closed_negative_projection {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (start : ℕ) {x : Ambient 3} (hc : x ∈ closure (suffixRoot B p start)) (hz : x.ofLp 2 < 0) :
    ∀ j : Fin 2, |x.ofLp 2| ≤ (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|) := by
  let Z : Set (Ambient 3) := {y | y.ofLp 2 < 0}
  have hZ : IsOpen Z := isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const
  have hnear : x ∈ closure (suffixRoot B p start ∩ Z) := by
    rw [_root_.mem_closure_iff] at hc ⊢
    intro O hO hxO
    obtain ⟨y,⟨hyO,hyZ⟩,hyU⟩ := hc (O ∩ Z) (hO.inter hZ) ⟨hxO,hz⟩
    exact ⟨y,hyO,hyU,hyZ⟩
  intro j
  let C : Set (Ambient 3) := {y | |y.ofLp 2| ≤ (1/10:ℝ)*(1/2-|y.ofLp j.castSucc|)}
  have hC : IsClosed C := isClosed_le
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    (continuous_const.mul (continuous_const.sub
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc))))
  have hsub : suffixRoot B p start ∩ Z ⊆ C := by
    rintro y ⟨hy,hz'⟩
    have hyz : y.ofLp 2 < 0 := hz'
    have hg := hy.resolve_left (fun h : y ∈ upperHalfSpace 2 => (not_lt_of_ge hyz.le) h)
    exact (suffix_graft_negative_halfPyramid B p start hg hyz.le j).le
  exact closure_minimal hsub hC hnear

theorem suffix_frontier_height_nonpos {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (start : ℕ) {x : Ambient 3} (hx : x ∈ frontier (suffixRoot B p start)) : x.ofLp 2 ≤ 0 := by
  have hn : x ∉ interior (suffixRoot B p start) := hx.2
  rw [(suffixRoot_open B p start).interior_eq] at hn
  exact le_of_not_gt (fun h => hn (Or.inl h))

/-- The boundary above the open planar footprint obeys the thin
projection inequality used by the retained-wall aperture. -/
theorem suffix_frontier_thin_projection {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ)
    {x : Ambient 3} (hx : x ∈ frontier (suffixRoot B p start)) (hfoot : x ∈ openFootprintWindow) :
    ∀ j : Fin 2, |x.ofLp 2| ≤ (1/10:ℝ)*(1/2-|x.ofLp j.castSucc|) := by
  have hn := suffix_frontier_height_nonpos B p start hx
  rcases hn.lt_or_eq with hn | hn
  · exact closed_negative_projection B p start (frontier_subset_closure hx) hn
  · intro j
    rw [hn,abs_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hfoot j).le)

/-- A genuine boundary can meet the artificial cutoff only at a root
base edge. There is no sloping-wall frontier to treat separately. -/
theorem suffix_cutoff_seam_projection {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (start : ℕ)
    {x : Ambient 3} (hx : x ∈ frontier (suffixRoot B p start)) (hw : x ∈ frontier horizontalPyramid) :
    x.ofLp 2 = 0 ∧ ∃ j : Fin 2, |x.ofLp j.castSucc| = 1/2 := by
  have hnP : x ∉ horizontalPyramid := by
    have hh : x ∉ interior horizontalPyramid := hw.2
    rwa [isOpen_horizontalPyramid.interior_eq] at hh
  have hz : x.ofLp 2 = 0 := by
    rcases (suffix_frontier_height_nonpos B p start hx).lt_or_eq with hh | hh
    · exfalso
      apply hnP
      intro j
      have hl := closed_negative_projection B p start (frontier_subset_closure hx) hh j
      have hpos : 0 < |x.ofLp 2| := abs_pos.mpr hh.ne
      change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp j.castSucc|)
      linarith only [hl,hpos]
    · exact hh
  refine ⟨hz,?_⟩
  have hle (j : Fin 2) : |x.ofLp j.castSucc| ≤ 1/2 := by
    have hclosed : IsClosed {y : Ambient 3 | |y.ofLp j.castSucc| ≤ (1/2:ℝ)} :=
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc)) continuous_const
    have hsub : horizontalPyramid ⊆ {y : Ambient 3 | |y.ofLp j.castSucc| ≤ (1/2:ℝ)} := by
      intro y hy
      have hh := hy j
      change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|) at hh
      change |y.ofLp j.castSucc| ≤ (1/2:ℝ)
      linarith only [hh,abs_nonneg (y.ofLp 2)]
    exact closure_minimal hsub hclosed (frontier_subset_closure hw)
  by_contra! he
  apply hnP
  intro j
  have hl := lt_of_le_of_ne (hle j) (he j)
  change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp j.castSucc|)
  rw [hz,abs_zero]
  exact mul_pos (by norm_num) (sub_pos.mpr hl)

end ABG4.MixedPrefixGeometry
