module

public import ABG4.PhysicalMixedLayout

@[expose] public section
namespace ABG4.MixedPhaseGeometry
open Set Filter Harmonic PhysicalStage PhysicalMixedLayout OrganizedSites RoundedGenerator SixFaces OctadicWhitney
open scoped Topology

noncomputable def H₀ : ℝ := 2*(Certificate.eps:ℝ)

theorem H₀_pos : 0 < H₀ := by norm_num [H₀,Certificate.eps]

theorem H₀_exact : H₀ = (2:ℝ)⁻¹^101 := by norm_num [H₀,Certificate.eps]

private theorem wall_margin : H₀ < (1/5:ℝ)*(1/2-(Certificate.c:ℝ)) := by
  norm_num [H₀,Certificate.eps,Certificate.c,Certificate.a,Certificate.w]

private theorem depth_and_support {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (x : Ambient 2) :
    let f := (positiveProfile B).height;
    -H₀ ≤ f x ∧ ((Certificate.c:ℝ) ≤ |x.ofLp 0| ∨ (Certificate.c:ℝ) ≤ |x.ofLp 1| → f x = 0) := by
  dsimp only
  have hz (ho : (Certificate.c:ℝ) ≤ |x.ofLp 0| ∨ (Certificate.c:ℝ) ≤ |x.ofLp 1|) :
      (positiveProfile B).height x = 0 := by
    apply roundedProfile_height_outer t B.nonpos B.support
    rcases ho with h0 | h1
    · rcases le_abs'.mp h0 with hl | hh
      · exact Or.inl hl
      · exact Or.inr (Or.inl hh)
    · rcases le_abs'.mp h1 with hl | hh
      · exact Or.inr (Or.inr (Or.inl hl))
      · exact Or.inr (Or.inr (Or.inr hh))
  refine ⟨?_,hz⟩
  by_cases ho : (Certificate.c:ℝ) ≤ |x.ofLp 0| ∨ (Certificate.c:ℝ) ≤ |x.ofLp 1|
  · rw [hz ho]
    exact neg_nonpos.mpr H₀_pos.le
  · push Not at ho
    have h0 := abs_lt.mp ho.1
    have h1 := abs_lt.mp ho.2
    obtain ⟨i,hi⟩ := exists_triangleCell x ⟨h0.1.le,h0.2.le⟩ ⟨h1.1.le,h1.2.le⟩
    have hd := OrientedFacetWindows.rounded_central_depth t B.depth B.nonpos i x hi
    change -H₀ ≤ (roundedProfile t B.nonpos B.support).height x
    rw [roundedProfile_height_triangle t B.nonpos B.support hi]
    exact (abs_le.mp hd).1

noncomputable def roof (x : Ambient 3) : ℝ :=
  min ((1/5:ℝ)*(1/2-|x.ofLp 0|)) ((1/5:ℝ)*(1/2-|x.ofLp 1|))

theorem pyramid_iff_roof (x : Ambient 3) :
    x ∈ horizontalPyramid ↔ |x.ofLp 2| < roof x := by
  change (∀ j : Fin 2, |x.ofLp 2| < (1/5)*(1/2-|x.ofLp j.castSucc|)) ↔ _
  rw [Fin.forall_fin_two]
  exact lt_min_iff.symm

theorem roof_pos {x : Ambient 3} (hx : x ∈ horizontalPyramid) : 0 < roof x :=
  (abs_nonneg _).trans_lt ((pyramid_iff_roof x).mp hx)

theorem profile_depth_above_floor {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ horizontalPyramid) :
    let f := (profileAt p (positiveProfile B) n).height (dropLast x);
    -H₀ ≤ f ∧ f ≤ 0 ∧ -roof x < f := by
  classical
  dsimp only
  by_cases hi : highLabel p n
  · rw [profileAt,ite_eq_left hi]
    have hs := depth_and_support B (dropLast x)
    refine ⟨hs.1,(positiveProfile B).height_nonpos _,?_⟩
    by_cases ho : (Certificate.c:ℝ) ≤ |(dropLast x).ofLp 0| ∨ (Certificate.c:ℝ) ≤ |(dropLast x).ofLp 1|
    · rw [hs.2 ho]
      exact neg_lt_zero.mpr (roof_pos hx)
    · push Not at ho
      have hmin : H₀ < roof x := by
        apply lt_min
        · exact wall_margin.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left ho.1.le _) (by norm_num))
        · exact wall_margin.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left ho.2.le _) (by norm_num))
      exact (neg_lt_neg hmin).trans_le hs.1
  · rw [profileAt,ite_eq_right hi,CapProfile.flat_height]
    exact ⟨neg_nonpos.mpr H₀_pos.le, le_rfl, neg_lt_zero.mpr (roof_pos hx)⟩

private def atHeight (x : Ambient 3) (z : ℝ) : Ambient 3 :=
  WithLp.toLp 2 (Fin.snoc (dropLast x).ofLp z)

@[simp] private theorem atHeight_xy (x : Ambient 3) (z : ℝ) : dropLast (atHeight x z) = dropLast x := by
  apply WithLp.ofLp_injective
  funext j
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast x).ofLp z j.castSucc = _
  exact Fin.snoc_castSucc _ _ _

@[simp] private theorem atHeight_z (x : Ambient 3) (z : ℝ) : (atHeight x z).ofLp 2 = z := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast x).ofLp z (Fin.last 2) = z
  exact Fin.snoc_last _ _

private theorem atHeight_roof (x : Ambient 3) (z : ℝ) : roof (atHeight x z) = roof x := by
  have h0 : (atHeight x z).ofLp 0 = x.ofLp 0 := by
    change (dropLast (atHeight x z)).ofLp 0 = (dropLast x).ofLp 0
    rw [atHeight_xy]
  have h1 : (atHeight x z).ofLp 1 = x.ofLp 1 := by
    change (dropLast (atHeight x z)).ofLp 1 = (dropLast x).ofLp 1
    rw [atHeight_xy]
  rw [roof,roof,h0,h1]

private theorem dist_atHeight (x : Ambient 3) (z : ℝ) :
    dist x (atHeight x z) = |x.ofLp 2-z| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  have h0 : (atHeight x z).ofLp 0 = x.ofLp 0 := by
    change (dropLast (atHeight x z)).ofLp 0 = (dropLast x).ofLp 0
    rw [atHeight_xy]
  have h1 : (atHeight x z).ofLp 1 = x.ofLp 1 := by
    change (dropLast (atHeight x z)).ofLp 1 = (dropLast x).ofLp 1
    rw [atHeight_xy]
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_three,h0,h1,atHeight_z,dist_self,dist_self,Real.dist_eq]
  simp

/-- Every new fluid point in a normalized site has an old fluid point
in that same pyramid, at distance at most the maximal graph depth. -/
theorem inward_companion {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ graphCap (profileAt p (positiveProfile B) n)) :
    ∃ y ∈ oldFluid, dist x y ≤ H₀ := by
  let a := roof x
  let f := (profileAt p (positiveProfile B) n).height (dropLast x)
  let z := x.ofLp 2
  have ha : 0 < a := roof_pos hx.1
  have hz : z < a := (abs_lt.mp ((pyramid_iff_roof x).mp hx.1)).2
  have hzf : f < z := hx.2
  have hd := profile_depth_above_floor B p n hx.1
  change -H₀ ≤ f ∧ f ≤ 0 ∧ -a < f at hd
  have hd' : 0 < a-f := sub_pos.mpr (hd.2.1.trans_lt ha)
  let r := (a-z)/(a-f)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hz.le) hd'.le
  have hr1 : r < 1 := (div_lt_one hd').mpr (by linarith only [hzf])
  let z' := a-a*r
  have hz' : 0 < z' := by
    have hlt := mul_lt_mul_of_pos_left hr1 ha
    change 0 < a-a*r
    linarith only [hlt]
  have hz'a : z' < a := by
    have hlt := mul_pos ha (div_pos (sub_pos.mpr hz) hd')
    change a-a*r < a
    linarith only [hlt]
  have hshift : z-z' = f*r := by
    dsimp only [z',r]
    field_simp [hd'.ne']
    ring
  refine ⟨atHeight x z',⟨?_,?_⟩,?_⟩
  · rw [pyramid_iff_roof,atHeight_roof,atHeight_z,abs_of_pos hz']
    exact hz'a
  · exact hz'
  · rw [dist_atHeight,show x.ofLp 2 = z from rfl,hshift,abs_mul,abs_of_nonneg hr0]
    calc
      |f| * r ≤ |f| * 1 := mul_le_mul_of_nonneg_left hr1.le (abs_nonneg _)
      _ = -f := by rw [mul_one,abs_of_nonpos hd.2.1]
      _ ≤ H₀ := by linarith only [hd.1]

/-- Solid points of the old pyramid have solid companions for the
installed profile in that same pyramid. -/
theorem outward_companion {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ horizontalPyramid) (hsolid : x ∉ oldFluid) :
    ∃ y ∈ horizontalPyramid, y ∉ graphCap (profileAt p (positiveProfile B) n) ∧ dist x y ≤ H₀ := by
  let f := (profileAt p (positiveProfile B) n).height (dropLast x)
  let z := x.ofLp 2
  have hz : z ≤ 0 := le_of_not_gt (fun h => hsolid ⟨hx,h⟩)
  have hd := profile_depth_above_floor B p n hx
  change -H₀ ≤ f ∧ f ≤ 0 ∧ -roof x < f at hd
  refine ⟨atHeight x (min z f), ?_, ?_, ?_⟩
  · rw [pyramid_iff_roof,atHeight_roof,atHeight_z]
    exact abs_lt.mpr ⟨lt_min ((abs_lt.mp ((pyramid_iff_roof x).mp hx)).1) hd.2.2,
      (min_le_left _ _).trans_lt ((abs_lt.mp ((pyramid_iff_roof x).mp hx)).2)⟩
  · intro h
    have hf : f < min z f := by
      have hh := h.2
      change (profileAt p (positiveProfile B) n).height (dropLast (atHeight x (min z f))) <
        (atHeight x (min z f)).ofLp 2 at hh
      simpa only [atHeight_xy,atHeight_z] using hh
    exact (not_lt_of_ge (min_le_right _ _)) hf
  · rw [dist_atHeight,show x.ofLp 2 = z from rfl,abs_of_nonneg (sub_nonneg.mpr (min_le_left z f))]
    rcases le_total z f with hh | hh
    · rw [min_eq_left hh,sub_self]
      exact H₀_pos.le
    · rw [min_eq_right hh]
      linarith only [hz,hd.1]

noncomputable abbrev stage {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  fluidStage p (positiveProfile B) (tree t p).site n

noncomputable abbrev window (t : Ambient 2 → ℝ) (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  siteWindow ((tree t p).site n)

noncomputable abbrev exponent (t : Ambient 2 → ℝ) (p : ℝ) (n : ℕ) : ℕ :=
  ((tree t p).site n).placement.exponent

private theorem stage_step_inward {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ stage B p (n+1)) (hw : x ∈ window t p n) :
    ∃ y ∈ stage B p n ∩ window t p n, dist x y ≤ H₀*octadicScale (exponent t p n) := by
  let s := (tree t p).site n
  have hnew := fluidStage_succ_inter_window p (positiveProfile B) (tree t p).site n (actual_stage_flat B p n)
  have hmem : x ∈ s.placement.chart '' graphCap (profileAt p (positiveProfile B) s.generation) := by
    change x ∈ siteCap p (positiveProfile B) ((tree t p).site n)
    exact hnew ▸ ⟨hx,hw⟩
  obtain ⟨v,hv,rfl⟩ := hmem
  obtain ⟨u,hu,hdu⟩ := inward_companion B p s.generation hv
  have hu' : s.placement.chart u ∈ siteOldFluid s := ⟨u,hu,rfl⟩
  refine ⟨s.placement.chart u, (actual_stage_flat B p n).symm ▸ hu', ?_⟩
  change dist (s.placement.place v) (s.placement.place u) ≤ _
  rw [s.placement.dist_place,mul_comm H₀]
  exact mul_le_mul_of_nonneg_left hdu (octadicScale_pos _).le

private theorem stage_step_outward {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∉ stage B p n) (hw : x ∈ window t p n) :
    ∃ y ∈ window t p n, y ∉ stage B p (n+1) ∧ dist x y ≤ H₀*octadicScale (exponent t p n) := by
  let s := (tree t p).site n
  obtain ⟨v,hv,rfl⟩ := hw
  have hvo : v ∉ oldFluid := by
    intro h
    have himage : s.placement.chart v ∈ siteOldFluid s := ⟨v,h,rfl⟩
    exact hx ((show s.placement.chart v ∈ stage B p n ∩ window t p n from
      (actual_stage_flat B p n).symm ▸ himage).1)
  obtain ⟨u,hu,hn,hd⟩ := outward_companion B p s.generation hv hvo
  have hu' : s.placement.chart u ∈ window t p n := ⟨u,hu,rfl⟩
  refine ⟨s.placement.chart u, hu', ?_, ?_⟩
  · intro h
    have hf : s.placement.chart u ∈ stage B p (n+1) ∩ window t p n := ⟨h,hu'⟩
    rw [fluidStage_succ_inter_window p (positiveProfile B) (tree t p).site n (actual_stage_flat B p n)] at hf
    obtain ⟨z,hz,he⟩ := hf
    exact hn (s.placement.chart.injective he ▸ hz)
  · change dist (s.placement.place v) (s.placement.place u) ≤ _
    rw [s.placement.dist_place,mul_comm H₀]
    exact mul_le_mul_of_nonneg_left hd (octadicScale_pos _).le

private theorem prefix_eq_of_level_eq {count : ℕ → ℕ} {u v : Word count}
    (hp : u <+: v) (he : OrganizedSites.level u = OrganizedSites.level v) : u = v := by
  obtain ⟨w,hw⟩ := hp
  rw [← hw,level_append] at he
  have hz : OrganizedSites.level w = 0 := by omega
  have hl : w.length = 0 := Nat.eq_zero_of_le_zero (hz ▸ length_le_level w)
  rw [List.length_eq_zero_iff.mp hl,List.append_nil] at hw
  exact hw

/-- Distinct sites at one physical width are incomparable, so their
actual pyramid windows have disjoint interiors. -/
theorem disjoint_same_width {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {i j : ℕ} (hij : i ≠ j) (he : exponent t p i = exponent t p j) :
    Disjoint (window t p i) (window t p j) := by
  let R := rules (roundedNodeHeight t) p
  let L := layout (roundedNodeHeight t) p
  let u := R.enumeration i
  let v := R.enumeration j
  have hu : R.index u = i := R.index_enumeration i
  have hv : R.index v = j := R.index_enumeration j
  have hlevels : OrganizedSites.level u.val = OrganizedSites.level v.val := by
    rw [← (L.site_metrics u).1, ← (L.site_metrics v).1]
    change (L.numbered.site (R.index u)).placement.exponent = (L.numbered.site (R.index v)).placement.exponent
    rw [hu,hv]
    exact he
  have hne : u ≠ v := fun h => hij (R.enumeration.injective h)
  have h₁ : ¬ u.val <+: v.val := fun h => hne (Subtype.ext (prefix_eq_of_level_eq h hlevels))
  have h₂ : ¬ v.val <+: u.val := fun h => hne (Subtype.ext (prefix_eq_of_level_eq h hlevels.symm)).symm
  have hd := (geometry B p).windows.incomparable_disjoint h₁ h₂
  change Disjoint (siteWindow (L.numbered.site (R.index u))) (siteWindow (L.numbered.site (R.index v))) at hd
  rwa [hu,hv] at hd

private theorem stage_mem_iff_avoids {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {m n : ℕ} (hmn : m ≤ n) {x : Ambient 3}
    (h : ∀ i, m ≤ i → i < n → x ∉ window t p i) :
    x ∈ stage B p n ↔ x ∈ stage B p m := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hmn]
  | succ n ih =>
    rcases hmn.eq_or_lt with hm | hm
    · rw [hm]
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hm
      have hn := h n hmn' (Nat.lt_succ_self n)
      have hstep : x ∈ stage B p (n+1) ↔ x ∈ stage B p n := by
        have he := fluidStage_succ_diff_window p (positiveProfile B) (tree t p).site n
        exact ⟨fun hx => (show x ∈ stage B p n \ window t p n from he ▸ ⟨hx,hn⟩).1,
          fun hx => (show x ∈ stage B p (n+1) \ window t p n from he.symm ▸ ⟨hx,hn⟩).1⟩
      exact hstep.trans (ih hmn' (fun i hi hin => h i hi (hin.trans (Nat.lt_succ_self n))))

/-- Directed companion bounds for the outward increase of an open fluid
set. Inclusion handles the two directions with zero distance. -/
structure PhaseComparison (U V : Set (Ambient 3)) (d : ℝ) : Prop where
  fluid_subset : U ⊆ V
  inward : ∀ x ∈ V, ∃ y ∈ U, dist x y ≤ d
  outward : ∀ x ∉ U, ∃ y ∉ V, dist x y ≤ d

namespace PhaseComparison

theorem refl (U : Set (Ambient 3)) : PhaseComparison U U 0 :=
  ⟨Subset.refl _, fun x hx => ⟨x,hx,dist_self x |>.le⟩, fun x hx => ⟨x,hx,dist_self x |>.le⟩⟩

theorem enlarge {U V : Set (Ambient 3)} {d e : ℝ} (h : PhaseComparison U V d) (he : d ≤ e) :
    PhaseComparison U V e := by
  refine ⟨h.fluid_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := h.inward x hx
    exact ⟨y,hy,hd.trans he⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := h.outward x hx
    exact ⟨y,hy,hd.trans he⟩

theorem trans {U V W : Set (Ambient 3)} {d e : ℝ}
    (h : PhaseComparison U V d) (g : PhaseComparison V W e) : PhaseComparison U W (d+e) := by
  refine ⟨h.fluid_subset.trans g.fluid_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := g.inward x hx
    obtain ⟨z,hz,hyz⟩ := h.inward y hy
    exact ⟨z,hz,(dist_triangle x y z).trans (by linarith only [hxy,hyz])⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h.outward x hx
    obtain ⟨z,hz,hyz⟩ := g.outward y hy
    exact ⟨z,hz,(dist_triangle x y z).trans (add_le_add hxy hyz)⟩

end PhaseComparison

/-- A complete or partial group of same-width installs moves either
phase at most one site depth. A companion in one window cannot meet
another window of this width. -/
theorem width_group_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {m n k : ℕ} (hmn : m ≤ n) (hlev : ∀ i, m ≤ i → i < n → exponent t p i = k) :
    PhaseComparison (stage B p m) (stage B p n) (H₀*octadicScale k) := by
  have hnon := mul_nonneg H₀_pos.le (octadicScale_pos k).le
  have hunique {x : Ambient 3} {i : ℕ} (hi : m ≤ i) (hin : i < n) (hxi : x ∈ window t p i) :
      ∀ j, m ≤ j → j < n → j ≠ i → x ∉ window t p j := by
    intro j hj hjn hne hxj
    exact Set.disjoint_left.mp (disjoint_same_width B p hne ((hlev j hj hjn).trans (hlev i hi hin).symm)) hxj hxi
  refine ⟨fluidStage_monotone p (positiveProfile B) (tree t p).site hmn, ?_, ?_⟩
  · intro x hx
    by_cases hmem : ∃ i, m ≤ i ∧ i < n ∧ x ∈ window t p i
    · obtain ⟨i,hi,hin,hxi⟩ := hmem
      have hx' := (stage_mem_iff_avoids B p (Nat.succ_le_of_lt hin) (x := x)
        (fun j hj hjn => hunique hi hin hxi j (by omega) hjn (by omega))).mp hx
      obtain ⟨y,hy,hd⟩ := stage_step_inward B p i hx' hxi
      have hy' := (stage_mem_iff_avoids B p hi (x := y)
        (fun j hj hji => hunique hi hin hy.2 j hj (hji.trans hin) hji.ne)).mp hy.1
      exact ⟨y,hy',hlev i hi hin ▸ hd⟩
    · have he := stage_mem_iff_avoids B p hmn (x := x) (fun j hj hjn h => hmem ⟨j,hj,hjn,h⟩)
      exact ⟨x,he.mp hx,(dist_self x).le.trans hnon⟩
  · intro x hx
    by_cases hmem : ∃ i, m ≤ i ∧ i < n ∧ x ∈ window t p i
    · obtain ⟨i,hi,hin,hxi⟩ := hmem
      have hno : x ∉ stage B p i := fun h =>
        hx ((stage_mem_iff_avoids B p hi (x := x)
          (fun j hj hji => hunique hi hin hxi j hj (hji.trans hin) hji.ne)).mp h)
      obtain ⟨y,hy,hn,hd⟩ := stage_step_outward B p i hno hxi
      have hy' : y ∉ stage B p n := fun h =>
        hn ((stage_mem_iff_avoids B p (Nat.succ_le_of_lt hin) (x := y)
          (fun j hj hjn => hunique hi hin hy j (by omega) hjn (by omega))).mp h)
      exact ⟨y,hy',hlev i hi hin ▸ hd⟩
    · have he := stage_mem_iff_avoids B p hmn (x := x) (fun j hj hjn h => hmem ⟨j,hj,hjn,h⟩)
      exact ⟨x,fun h => hx (he.mp h),(dist_self x).le.trans hnon⟩

/-- The index after every site of width at least `8⁻ᴺ` has been installed. -/
noncomputable def cutoff (t : Ambient 2 → ℝ) (p : ℝ) (N : ℕ) : ℕ :=
  (physical_width_cutoff t p N).choose

theorem cutoff_spec (t : Ambient 2 → ℝ) (p : ℝ) (N j : ℕ) :
    j < cutoff t p N ↔ exponent t p j ≤ N := (physical_width_cutoff t p N).choose_spec j

theorem cutoff_monotone (t : Ambient 2 → ℝ) (p : ℝ) : Monotone (cutoff t p) := by
  intro N M h
  by_contra! hlt
  have hp := (cutoff_spec t p N (cutoff t p M)).mp hlt
  exact (Nat.lt_irrefl _) ((cutoff_spec t p M (cutoff t p M)).mpr (hp.trans h))

private theorem clipped_group {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (m N : ℕ) :
    PhaseComparison (stage B p (min m (cutoff t p N))) (stage B p (min m (cutoff t p (N+1))))
      (H₀*octadicScale (N+1)) := by
  apply width_group_phase B p (min_le_min le_rfl (cutoff_monotone t p (Nat.le_succ N)))
  intro j hj hjn
  have hcuts : j < cutoff t p (N+1) := hjn.trans_le (min_le_right _ _)
  have hlarge : ¬ j < cutoff t p N := by
    intro ht
    have hm : j < m := hjn.trans_le (min_le_left _ _)
    exact (not_lt_of_ge hj) (lt_min hm ht)
  have hlo : ¬ exponent t p j ≤ N := fun hle => hlarge ((cutoff_spec t p N j).mpr hle)
  have hhi := (cutoff_spec t p (N+1) j).mp hcuts
  exact Nat.le_antisymm hhi (Nat.succ_le_of_lt (lt_of_not_ge hlo))

theorem octadicScale_succ (N : ℕ) : octadicScale (N+1) = octadicScale N/8 := by
  rw [octadicScale_add]
  norm_num [octadicScale,div_eq_mul_inv]

theorem clipped_tail_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (m N j : ℕ) :
    PhaseComparison (stage B p (min m (cutoff t p N))) (stage B p (min m (cutoff t p (N+j))))
      (H₀/7*(octadicScale N-octadicScale (N+j))) := by
  induction j with
  | zero => simpa using PhaseComparison.refl (stage B p (min m (cutoff t p N)))
  | succ j ih =>
    have ht := ih.trans (clipped_group B p m (N+j))
    have hs : H₀/7*(octadicScale N-octadicScale (N+j)) + H₀*octadicScale (N+j+1) =
        H₀/7*(octadicScale N-octadicScale (N+j+1)) := by
      rw [octadicScale_succ (N+j)]
      ring
    rw [hs] at ht
    exact ht

/-- Bilateral omission control for every finite stage, including a
truncated final group or a stage at or before the coarse cutoff. -/
theorem finite_tail_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (m N : ℕ) :
    PhaseComparison (stage B p (min m (cutoff t p N))) (stage B p m) (H₀*octadicScale N/7) := by
  let k := max N (exponent t p m)
  have hNk : N ≤ k := le_max_left _ _
  have he : N+(k-N) = k := Nat.add_sub_of_le hNk
  have hm : m < cutoff t p k := (cutoff_spec t p k m).mpr (le_max_right _ _)
  have ht := clipped_tail_phase B p m N (k-N)
  rw [he,min_eq_left hm.le] at ht
  exact ht.enlarge (by nlinarith only [H₀_pos,octadicScale_pos k])

theorem eventualFluid_eq_union_stages {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    horizontalRoot (mixedGraft B p) = ⋃ m, stage B p m :=
  (fluidStage_union p (positiveProfile B) (tree t p).site).symm

/-- The exact infinite-width tail bound for the actual increasing
union. Solid companions survive all subsequent installs by compactness. -/
theorem limiting_tail_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :
    PhaseComparison (stage B p (cutoff t p N)) (horizontalRoot (mixedGraft B p))
      (H₀*octadicScale N/7) := by
  rw [eventualFluid_eq_union_stages]
  let C := cutoff t p N
  let d := H₀*octadicScale N/7
  have hd : 0 ≤ d := div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num)
  refine ⟨subset_iUnion _ C,?_,?_⟩
  · intro x hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hdy⟩ := (finite_tail_phase B p m N).inward x hm
    exact ⟨y,fluidStage_monotone p (positiveProfile B) (tree t p).site (min_le_right m C) hy,hdy⟩
  · intro x hx
    let K (m : ℕ) := Metric.closedBall x d ∩ (stage B p m)ᶜ
    have hm (m : ℕ) : (K m).Nonempty := by
      have hcoarse : x ∉ stage B p (min m C) := fun h =>
        hx (fluidStage_monotone p (positiveProfile B) (tree t p).site (min_le_right m C) h)
      obtain ⟨y,hy,hdy⟩ := (finite_tail_phase B p m N).outward x hcoarse
      exact ⟨y,Metric.mem_closedBall.mpr (by rwa [dist_comm]),hy⟩
    have hclosed (m : ℕ) : IsClosed (K m) := Metric.isClosed_closedBall.inter
      (fluidStage_open p (positiveProfile B) (tree t p).site m).isClosed_compl
    have hcompact : IsCompact (K 0) := (isCompact_closedBall x d).of_isClosed_subset (hclosed 0) inter_subset_left
    have hnest (m : ℕ) : K (m+1) ⊆ K m := inter_subset_inter_right _ (compl_subset_compl.mpr
      (fluidStage_monotone p (positiveProfile B) (tree t p).site (Nat.le_succ m)))
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hnest hm hcompact hclosed
    refine ⟨y,?_,?_⟩
    · intro hy'
      obtain ⟨m,hym⟩ := mem_iUnion.mp hy'
      exact (mem_iInter.mp hy m).2 hym
    · exact dist_comm y x ▸ (Metric.mem_closedBall.mp (mem_iInter.mp hy 0).1)

/-- Comparison of both closed phases, in the form used by local
two-sided phase models. A model may be restricted to any testing ball. -/
structure ClosedPhaseComparison (U V : Set (Ambient 3)) (d : ℝ) : Prop where
  fluid : ∀ x ∈ closure V, ∃ y ∈ closure U, dist x y ≤ d
  fluid_rev : ∀ x ∈ closure U, ∃ y ∈ closure V, dist x y ≤ d
  solid : ∀ x ∉ V, ∃ y ∉ U, dist x y ≤ d
  solid_rev : ∀ x ∉ U, ∃ y ∉ V, dist x y ≤ d

theorem PhaseComparison.closed {U V : Set (Ambient 3)} {d : ℝ}
    (h : PhaseComparison U V d) (hd : 0 ≤ d) : ClosedPhaseComparison U V d := by
  have hsub : V ⊆ Metric.cthickening d U := by
    intro x hx
    obtain ⟨y,hy,hdy⟩ := h.inward x hx
    exact Metric.mem_cthickening_of_dist_le x y d U hy hdy
  refine ⟨?_,fun x hx => ⟨x,closure_mono h.fluid_subset hx,(dist_self x).le.trans hd⟩,
    fun x hx => ⟨x,fun hx' => hx (h.fluid_subset hx'),(dist_self x).le.trans hd⟩,h.outward⟩
  intro x hx
  have hth := closure_minimal hsub Metric.isClosed_cthickening hx
  rw [Metric.cthickening_eq_biUnion_closedBall U hd] at hth
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hth
  exact ⟨y,hy,Metric.mem_closedBall.mp hxy⟩

theorem finite_tail_closed_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (m N : ℕ) :
    ClosedPhaseComparison (stage B p (min m (cutoff t p N))) (stage B p m) (H₀*octadicScale N/7) :=
  (finite_tail_phase B p m N).closed (div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num))

theorem limiting_tail_closed_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (N : ℕ) :
    ClosedPhaseComparison (stage B p (cutoff t p N)) (horizontalRoot (mixedGraft B p))
      (H₀*octadicScale N/7) :=
  (limiting_tail_phase B p N).closed (div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num))

private theorem frontier_in_ball_of_opposite_phase {U : Set (Ambient 3)} (hU : IsOpen U)
    {c x y : Ambient 3} {d : ℝ} (hx : x ∈ Metric.closedBall c d) (hxo : x ∉ U)
    (hy : y ∈ Metric.closedBall c d) (hyc : y ∈ closure U) :
    ∃ z ∈ frontier U, z ∈ Metric.closedBall c d := by
  by_cases hf : y ∈ frontier U
  · exact ⟨y,hf,hy⟩
  · have hyU : y ∈ U := by
      have h : y ∈ closure U \ frontier U := ⟨hyc,hf⟩
      rwa [closure_sdiff_frontier,hU.interior_eq] at h
    by_contra! h
    have hsub := (convex_closedBall c d).isPreconnected.subset_of_closure_inter_subset hU
      ⟨y,hy,hyU⟩ (by
        intro z hz
        have h' : z ∈ closure U \ frontier U := ⟨hz.1,fun hf' => h z hf' hz.2⟩
        rwa [closure_sdiff_frontier,hU.interior_eq] at h')
    exact hxo (hsub hx)

/-- The same bilateral estimate holds for the two frontiers. -/
theorem ClosedPhaseComparison.frontiers {U V : Set (Ambient 3)} {d : ℝ}
    (h : ClosedPhaseComparison U V d) (hU : IsOpen U) (hV : IsOpen V) :
    (∀ x ∈ frontier V, ∃ y ∈ frontier U, dist x y ≤ d) ∧
    (∀ x ∈ frontier U, ∃ y ∈ frontier V, dist x y ≤ d) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h.fluid x (frontier_subset_closure hx)
    have hxo : x ∉ V := by simpa only [frontier, hV.interior_eq] using hx.2
    obtain ⟨w,hw,hdw⟩ := h.solid x hxo
    have hwd : w ∈ Metric.closedBall x d := Metric.mem_closedBall.mpr (by rwa [dist_comm])
    have hyd : y ∈ Metric.closedBall x d := Metric.mem_closedBall.mpr (by rwa [dist_comm])
    obtain ⟨z,hz,hzd⟩ := frontier_in_ball_of_opposite_phase hU hwd hw hyd hy
    exact ⟨z,hz,dist_comm z x ▸ Metric.mem_closedBall.mp hzd⟩
  · intro x hx
    have hxo : x ∉ U := by simpa only [frontier, hU.interior_eq] using hx.2
    obtain ⟨w,hw,hdw⟩ := h.solid_rev x hxo
    obtain ⟨y,hy,hxy⟩ := h.fluid_rev x (frontier_subset_closure hx)
    have hwd : w ∈ Metric.closedBall x d := Metric.mem_closedBall.mpr (by rwa [dist_comm])
    have hyd : y ∈ Metric.closedBall x d := Metric.mem_closedBall.mpr (by rwa [dist_comm])
    obtain ⟨z,hz,hzd⟩ := frontier_in_ball_of_opposite_phase hV hwd hw hyd hy
    exact ⟨z,hz,dist_comm z x ▸ Metric.mem_closedBall.mp hzd⟩

private theorem coord_dist_le (x y : Ambient 3) (j : Fin 3) : |x.ofLp j - y.ofLp j| ≤ dist x y := by
  simpa only [dist_eq_norm,WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) j

private theorem inset_margin : H₀ + 1/25 < (1/5:ℝ)*(1/2-(Certificate.c:ℝ)-1/25) := by
  norm_num [H₀,Certificate.eps,Certificate.c,Certificate.a,Certificate.w]

/-- The actual altered strip inside a normalized site is distant from
the pyramid wall. The estimate uses the rounded graph's support and
depth, including a low site with empty altered strip. -/
theorem altered_strip_wall {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ graphCap (profileAt p (positiveProfile B) n) \ oldFluid) :
    Metric.ball x (1/25) ⊆ horizontalPyramid := by
  have hz : x.ofLp 2 ≤ 0 := le_of_not_gt (fun hh => hx.2 ⟨hx.1.1,hh⟩)
  have hd := profile_depth_above_floor B p n hx.1.1
  have hp : (profileAt p (positiveProfile B) n).height (dropLast x) < x.ofLp 2 := hx.1.2
  have hheight : |x.ofLp 2| ≤ H₀ := by
    rw [abs_of_nonpos hz]
    dsimp only at hd
    linarith only [hd.1,hp]
  have hc : ∀ j : Fin 2, |x.ofLp j.castSucc| < (Certificate.c:ℝ) := by
    classical
    have hi : highLabel p n := by
      by_contra h
      rw [profileAt,ite_eq_right h,CapProfile.flat_height] at hp
      exact (not_lt_of_ge hz) hp
    rw [profileAt,ite_eq_left hi] at hp
    have hnot : ¬ ((Certificate.c:ℝ) ≤ |(dropLast x).ofLp 0| ∨
        (Certificate.c:ℝ) ≤ |(dropLast x).ofLp 1|) := by
      intro ho
      rw [(depth_and_support B (dropLast x)).2 ho] at hp
      exact (not_lt_of_ge hz) hp
    change ∀ j : Fin 2, |(dropLast x).ofLp j| < (Certificate.c:ℝ)
    rw [Fin.forall_fin_two]
    push Not at hnot
    exact hnot
  intro y hy j
  have hnorm (i : Fin 3) : |y.ofLp i| ≤ |x.ofLp i|+dist y x := by
    calc
      |y.ofLp i| = |(y.ofLp i-x.ofLp i)+x.ofLp i| := by rw [sub_add_cancel]
      _ ≤ |y.ofLp i-x.ofLp i|+|x.ofLp i| := abs_add_le _ _
      _ ≤ _ := by linarith only [coord_dist_le y x i]
  have hr := Metric.mem_ball.mp hy
  have hb := hnorm 2
  have hn := hnorm j.castSucc
  change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|)
  linarith only [hheight,hb,hn,hr,hc j,inset_margin]

theorem physical_altered_strip_wall {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {x : Ambient 3} (hx : x ∈ stage B p (n+1) \ stage B p n) :
    Metric.ball x (octadicScale (exponent t p n)/25) ⊆ window t p n := by
  let s := (tree t p).site n
  have hsucc := fluidStage_succ p (positiveProfile B) (tree t p).site n
  have hcap : x ∈ siteCap p (positiveProfile B) s := by
    have hh : x ∈ stage B p n ∪ siteCap p (positiveProfile B) s := hsucc ▸ hx.1
    exact hh.resolve_left hx.2
  obtain ⟨v,hv,rfl⟩ := hcap
  have ho : v ∉ oldFluid := by
    intro h
    have ho' : s.placement.chart v ∈ siteOldFluid s := ⟨v,h,rfl⟩
    exact hx.2 ((show s.placement.chart v ∈ stage B p n ∩ window t p n from
      (actual_stage_flat B p n).symm ▸ ho').1)
  intro y hy
  let u := s.placement.chart.symm y
  have heu : s.placement.chart u = y := s.placement.chart.apply_symm_apply y
  have hdy : dist (s.placement.place u) (s.placement.place v) <
      octadicScale (exponent t p n)/25 := by
    change dist (s.placement.chart u) (s.placement.chart v) < _
    rw [heu]
    exact Metric.mem_ball.mp hy
  rw [s.placement.dist_place] at hdy
  have hdu : dist u v < 1/25 := by
    change octadicScale s.placement.exponent * dist u v < octadicScale s.placement.exponent/25 at hdy
    rw [div_eq_mul_one_div] at hdy
    exact lt_of_mul_lt_mul_left hdy (octadicScale_pos _).le
  exact ⟨u,altered_strip_wall B p s.generation ⟨hv,ho⟩ hdu,heu⟩

/-- An epigraph on the indicated physical ball, expressed in a single
oriented Euclidean similarity chart. -/
structure LocalGraphChart (D : Set (Ambient 3)) (z : Ambient 3) (r : ℝ) where
  chart : OctadicPlacement
  height : Ambient 2 → ℝ
  slope : ∀ x y, |height x-height y| ≤ (Certificate.slope:ℝ)*dist x y
  fluid : ∀ x ∈ Metric.ball z r, x ∈ D ↔ height (dropLast (chart.chart.symm x)) < (chart.chart.symm x).ofLp 2

theorem finite_stage_marked_graph_chart {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : ∀ n x y, |(profileAt p (positiveProfile B) n).height x -
      (profileAt p (positiveProfile B) n).height y| ≤ (Certificate.slope:ℝ)*dist x y)
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hwidth : ∀ j < m, 160*r ≤ octadicScale (exponent t p j))
    {z : Ambient 3} (hz : z ∈ frontier (stage B p m)) :
    ∃ C : LocalGraphChart (stage B p m) z r, ∃ P : CapProfile,
      C.height = P.height ∧ (P = CapProfile.flat ∨ ∃ j, P = profileAt p (positiveProfile B) j) := by
  induction m generalizing z with
  | zero =>
    refine ⟨⟨OctadicPlacement.unit,CapProfile.flat.height,?_,?_⟩,
      CapProfile.flat,rfl,Or.inl rfl⟩
    · intro x y
      simp [CapProfile.flat_height, Certificate.slope, dist_nonneg]
    · intro x _
      change x ∈ fluidStage p (positiveProfile B) (tree t p).site 0 ↔ _
      rw [fluidStage_zero]
      have hh : OctadicPlacement.unit.chart.symm x = x := by
        apply OctadicPlacement.unit.chart.injective
        rw [Homeomorph.apply_symm_apply,OctadicPlacement.unit_chart_apply]
      rw [hh, CapProfile.flat_height]
      rfl
  | succ m ih =>
    let D := stage B p m
    let E := stage B p (m+1)
    let W := window t p m
    let s := (tree t p).site m
    by_cases ho : ∃ x ∈ E \ D, x ∈ Metric.ball z r
    · obtain ⟨x,hx,hxz⟩ := ho
      have hsub : Metric.ball z r ⊆ W := by
        intro y hy
        apply physical_altered_strip_wall B p m hx
        apply Metric.mem_ball.mpr
        have h1 := Metric.mem_ball.mp hxz
        have h2 := Metric.mem_ball.mp hy
        rw [dist_comm x z] at h1
        have hw := hwidth m (Nat.lt_succ_self _)
        linarith only [dist_triangle y z x,h1,h2,hw,hr]
      refine ⟨⟨s.placement,(profileAt p (positiveProfile B) s.generation).height,hLip _,?_⟩,
        profileAt p (positiveProfile B) s.generation,rfl,Or.inr ⟨s.generation,rfl⟩⟩
      intro y hy
      let u := s.placement.chart.symm y
      have hu : s.placement.chart u = y := s.placement.chart.apply_symm_apply y
      have hW := hsub hy
      have hnew := fluidStage_succ_inter_window p (positiveProfile B) (tree t p).site m (actual_stage_flat B p m)
      have huW : u ∈ horizontalPyramid := by
        obtain ⟨v,hv,he⟩ := hW
        exact s.placement.chart.injective (he.trans hu.symm) ▸ hv
      refine ⟨?_,?_⟩
      · intro hy'
        have hf : y ∈ siteCap p (positiveProfile B) s := hnew ▸ ⟨hy',hW⟩
        obtain ⟨v,hv,he⟩ := hf
        have hEq : v = u := s.placement.chart.injective (he.trans hu.symm)
        have hv' := hv.2
        change (profileAt p (positiveProfile B) s.generation).height (dropLast v) < v.ofLp 2 at hv'
        rw [hEq] at hv'
        exact hv'
      · intro h
        have hy' : y ∈ siteCap p (positiveProfile B) s := ⟨u,⟨huW,h⟩,hu⟩
        exact (show y ∈ E ∩ W from hnew.symm ▸ hy').1
    · have he : E ∩ Metric.ball z r = D ∩ Metric.ball z r := by
        apply le_antisymm
        · rintro y ⟨hyE,hyz⟩
          exact ⟨by by_contra hn; exact ho ⟨y,⟨hyE,hn⟩,hyz⟩,hyz⟩
        · exact inter_subset_inter_left _ (fluidStage_monotone p (positiveProfile B) (tree t p).site (Nat.le_succ m))
      have hzb : z ∈ Metric.ball z r := Metric.mem_ball_self hr
      have hzE : z ∈ frontier (E ∩ Metric.ball z r) ∩ Metric.ball z r := by
        rw [frontier_inter_open_inter Metric.isOpen_ball]
        exact ⟨hz,hzb⟩
      rw [he,frontier_inter_open_inter Metric.isOpen_ball] at hzE
      obtain ⟨C, P, hCP, hForm⟩ := ih (fun j hj => hwidth j (hj.trans (Nat.lt_succ_self _))) hzE.1
      refine ⟨⟨C.chart,C.height,C.slope,?_⟩,P,hCP,hForm⟩
      intro y hy
      have hyiff : y ∈ E ↔ y ∈ D :=
        ⟨fun h => (show y ∈ D ∩ Metric.ball z r from he ▸ ⟨h,hy⟩).1,
          fun h => (show y ∈ E ∩ Metric.ball z r from he.symm ▸ ⟨h,hy⟩).1⟩
      exact hyiff.trans (C.fluid y hy)

theorem finite_stage_graph_chart {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : ∀ n x y, |(profileAt p (positiveProfile B) n).height x -
      (profileAt p (positiveProfile B) n).height y| ≤ (Certificate.slope:ℝ)*dist x y)
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hwidth : ∀ j < m, 160*r ≤ octadicScale (exponent t p j))
    {z : Ambient 3} (hz : z ∈ frontier (stage B p m)) : Nonempty (LocalGraphChart (stage B p m) z r) := by
  obtain ⟨C, _, _, _⟩ := finite_stage_marked_graph_chart B p hLip hr m hwidth hz
  exact ⟨C⟩

abbrev ProfileSlope {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) : Prop :=
  ∀ n x y, |(profileAt p (positiveProfile B) n).height x -
    (profileAt p (positiveProfile B) n).height y| ≤ (Certificate.slope:ℝ)*dist x y

noncomputable def smallError : ℝ := (2:ℝ)⁻¹^80

private theorem smallError_nonneg : 0 ≤ smallError := by norm_num [smallError]

private theorem smallError_lt_ten : smallError < 10 := by norm_num [smallError]

private theorem smallError_budget : H₀*128000/7 < smallError := by
  norm_num [H₀,smallError,Certificate.eps]

private theorem select_coarse_width {r : ℝ} (hr : 0 < r) (hsmall : 16000*r ≤ 1) :
    ∃ N, 16000*r ≤ octadicScale N ∧ octadicScale N < 128000*r := by
  classical
  have hpos : 0 < 16000*r := by positivity
  have hN : ∃ j, octadicScale j < 16000*r :=
    (width_tendsto_zero.eventually (eventually_lt_nhds hpos)).exists
  have hj0 : Nat.find hN ≠ 0 := by
    intro he
    have hm := Nat.find_spec hN
    rw [he] at hm
    have hunit : octadicScale 0 = 1 := by norm_num [octadicScale]
    exact (not_lt_of_ge hsmall) (hunit ▸ hm)
  obtain ⟨N,he⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hL : 16000*r ≤ octadicScale N := by
    apply le_of_not_gt
    apply Nat.find_min hN
    rw [he]
    exact Nat.lt_succ_self _
  have hU := Nat.find_spec hN
  rw [he,octadicScale_succ] at hU
  exact ⟨N,hL,by linarith only [hU]⟩

/-- At a true boundary point and scale, the coarse graph is available
on a ball containing the entire physical testing ball. Both closed
phases have companions within the same uniform discrepancy. -/
structure BilateralGraphModel (D : Set (Ambient 3)) (z : Ambient 3) (r : ℝ) where
  coarse : Set (Ambient 3)
  coarse_open : IsOpen coarse
  center : Ambient 3
  center_boundary : center ∈ frontier coarse
  error : ℝ
  error_nonneg : 0 ≤ error
  error_small : error < smallError*r
  center_dist : dist z center ≤ error
  open_phases : PhaseComparison coarse D error
  phases : ClosedPhaseComparison coarse D error
  graph : LocalGraphChart coarse center (100*r)
  ball_inside : Metric.ball z (90*r) ⊆ Metric.ball center (100*r)

private theorem assemble_stage_model {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : ProfileSlope B p) {D : Set (Ambient 3)} (hD : IsOpen D)
    {r : ℝ} (hr : 0 < r) {z : Ambient 3} (hz : z ∈ frontier D)
    (m : ℕ) (hwidth : ∀ j < m, 16000*r ≤ octadicScale (exponent t p j))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < smallError*r)
    (hc : PhaseComparison (stage B p m) D d) : Nonempty (BilateralGraphModel D z r) := by
  let U := stage B p m
  have hU : IsOpen U := fluidStage_open p (positiveProfile B) (tree t p).site m
  have hph := hc.closed hd
  obtain ⟨y,hy,hdy⟩ := (hph.frontiers hU hD).1 z hz
  have hp : 0 < 100*r := by positivity
  have hrw (j : ℕ) (hj : j < m) : 160*(100*r) ≤ octadicScale (exponent t p j) := by
    linarith only [hwidth j hj]
  obtain ⟨C⟩ := finite_stage_graph_chart B p hLip hp m hrw hy
  refine ⟨⟨U,hU,y,hy,d,hd,hd',hdy,hc,hph,C,?_⟩⟩
  intro x hx
  have he : smallError*r < 10*r := mul_lt_mul_of_pos_right smallError_lt_ten hr
  have hdist := Metric.mem_ball.mp hx
  apply Metric.mem_ball.mpr
  linarith only [hdist,hdy,hd',he,dist_triangle x z y]

private theorem group_zero_phase {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {m : ℕ} (hm : m ≤ cutoff t p 0) :
    PhaseComparison (stage B p 0) (stage B p m) H₀ := by
  have h' := width_group_phase B p (Nat.zero_le m) (k := 0)
    (fun j _ hj => Nat.eq_zero_of_le_zero ((cutoff_spec t p 0 j).mp (hj.trans_le hm)))
  simpa only [octadicScale,pow_zero,inv_one,mul_one] using h'

private theorem large_scale_error {r : ℝ} (hr : 1 < 16000*r) : H₀+H₀*octadicScale 0/7 < smallError*r := by
  have hunit : octadicScale 0 = 1 := by norm_num [octadicScale]
  have hrp : 0 < r := by linarith only [hr]
  rw [hunit]
  nlinarith only [mul_lt_mul_of_pos_left hr H₀_pos,mul_lt_mul_of_pos_right smallError_budget hrp]

/-- The actual finite growth stage has the bilateral coarse model at
every boundary point, including when its final width group is partial. -/
theorem finite_stage_bilateral_graph {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : ProfileSlope B p) (m : ℕ) {z : Ambient 3} (hz : z ∈ frontier (stage B p m))
    {r : ℝ} (hr : 0 < r) : Nonempty (BilateralGraphModel (stage B p m) z r) := by
  have hD := fluidStage_open p (positiveProfile B) (tree t p).site m
  by_cases hsmall : 16000*r ≤ 1
  · obtain ⟨N,hL,hU⟩ := select_coarse_width hr hsmall
    have hd : 0 ≤ H₀*octadicScale N/7 := div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num)
    have hd' : H₀*octadicScale N/7 < smallError*r := by
      nlinarith only [mul_lt_mul_of_pos_left hU H₀_pos,
        mul_lt_mul_of_pos_right smallError_budget hr]
    refine assemble_stage_model B p hLip hD hr hz (min m (cutoff t p N)) ?_ hd hd' (finite_tail_phase B p m N)
    intro j hj
    exact hL.trans (width_antitone ((cutoff_spec t p N j).mp (hj.trans_le (min_le_right _ _))))
  · have h0 := group_zero_phase B p (min_le_right m (cutoff t p 0))
    have hd : 0 ≤ H₀+H₀*octadicScale 0/7 :=
      add_nonneg H₀_pos.le (div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num))
    exact assemble_stage_model B p hLip hD hr hz 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
      hd (large_scale_error (lt_of_not_ge hsmall)) (h0.trans (finite_tail_phase B p m 0))

/-- The actual limiting graft has a bilateral coarse Lipschitz graph
at every boundary point and every positive spatial scale. -/
theorem limiting_bilateral_graph {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (hLip : ProfileSlope B p) {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {r : ℝ} (hr : 0 < r) : Nonempty (BilateralGraphModel (horizontalRoot (mixedGraft B p)) z r) := by
  have hD := (mixedGraft_topology B p).2.2.2.1
  by_cases hsmall : 16000*r ≤ 1
  · obtain ⟨N,hL,hU⟩ := select_coarse_width hr hsmall
    have hd : 0 ≤ H₀*octadicScale N/7 := div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num)
    have hd' : H₀*octadicScale N/7 < smallError*r := by
      nlinarith only [mul_lt_mul_of_pos_left hU H₀_pos,
        mul_lt_mul_of_pos_right smallError_budget hr]
    refine assemble_stage_model B p hLip hD hr hz (cutoff t p N) ?_ hd hd' (limiting_tail_phase B p N)
    intro j hj
    exact hL.trans (width_antitone ((cutoff_spec t p N j).mp hj))
  · have h0 := group_zero_phase B p (le_rfl (a := cutoff t p 0))
    have hd : 0 ≤ H₀+H₀*octadicScale 0/7 :=
      add_nonneg H₀_pos.le (div_nonneg (mul_nonneg H₀_pos.le (octadicScale_pos _).le) (by norm_num))
    exact assemble_stage_model B p hLip hD hr hz 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
      hd (large_scale_error (lt_of_not_ge hsmall)) (h0.trans (limiting_tail_phase B p 0))

private theorem dropLast_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

noncomputable def LocalGraphChart.physicalGap {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (x : Ambient 3) : ℝ :=
  let v := C.chart.chart.symm x
  octadicScale C.chart.exponent * (v.ofLp 2-C.height (dropLast v))

theorem LocalGraphChart.physicalGap_change {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (x y : Ambient 3) :
    |C.physicalGap x-C.physicalGap y| ≤ (1+(Certificate.slope:ℝ))*dist x y := by
  let s := C.chart
  let u := s.chart.symm x
  let v := s.chart.symm y
  let w := octadicScale s.exponent
  have hw : 0 < w := octadicScale_pos _
  have hoa : s.chart u = x := s.chart.apply_symm_apply x
  have hob : s.chart v = y := s.chart.apply_symm_apply y
  have hd : dist x y = w*dist u v := by
    rw [← hoa,← hob]
    exact s.dist_place u v
  have hL : 0 ≤ (Certificate.slope:ℝ) := by norm_num [Certificate.slope]
  have hH := (C.slope (dropLast u) (dropLast v)).trans
    (mul_le_mul_of_nonneg_left (dropLast_dist_le u v) hL)
  have h0 : |(u.ofLp 2 - C.height (dropLast u)) - (v.ofLp 2 - C.height (dropLast v))| ≤
      (1+(Certificate.slope:ℝ))*dist u v := by
    rw [show (u.ofLp 2-C.height (dropLast u))-(v.ofLp 2-C.height (dropLast v)) =
      (u.ofLp 2-v.ofLp 2)+(-(C.height (dropLast u)-C.height (dropLast v))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [coord_dist_le u v 2,hH]
  change |w*(u.ofLp 2-C.height (dropLast u))-w*(v.ofLp 2-C.height (dropLast v))| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos hw,hd]
  exact (mul_le_mul_of_nonneg_left h0 hw.le).trans_eq (by ring)

theorem LocalGraphChart.physicalGap_test {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) {x : Ambient 3} (hx : x ∈ Metric.ball z r) :
    x ∈ U ↔ 0 < C.physicalGap x := by
  rw [C.fluid x hx,LocalGraphChart.physicalGap,mul_pos_iff_of_pos_left (octadicScale_pos _),sub_pos]

/-- On the actual testing ball, the coarse epigraph lies in the real
fluid. The real fluid lies above that graph lowered by the physical
vertical error `(1+L)d`. -/
theorem BilateralGraphModel.local_gap {D : Set (Ambient 3)} {z x : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hr : 0 < r) (hx : x ∈ Metric.ball z (90*r)) :
    (0 < M.graph.physicalGap x → x ∈ D) ∧
    (x ∈ D → -(1+(Certificate.slope:ℝ))*M.error < M.graph.physicalGap x) := by
  refine ⟨fun h => M.open_phases.fluid_subset ((M.graph.physicalGap_test (M.ball_inside hx)).mpr h),?_⟩
  intro h
  obtain ⟨y,hy,hdy⟩ := M.open_phases.inward x h
  have h5 : M.error < 5*r := M.error_small.trans (mul_lt_mul_of_pos_right (by norm_num [smallError]) hr)
  have hyb : y ∈ Metric.ball M.center (100*r) := by
    have hxy := dist_triangle y x z
    have hyz := dist_triangle y z M.center
    have hxz := Metric.mem_ball.mp hx
    rw [dist_comm y x] at hxy
    apply Metric.mem_ball.mpr
    linarith only [hxy,hyz,M.center_dist,hdy,h5,hxz]
  have hygap := (M.graph.physicalGap_test hyb).mp hy
  have hs : 0 ≤ 1+(Certificate.slope:ℝ) := by norm_num [Certificate.slope]
  have hbound := (M.graph.physicalGap_change x y).trans (mul_le_mul_of_nonneg_left hdy hs)
  linarith only [hygap,(abs_le.mp hbound).1]

theorem BilateralGraphModel.local_gap_small {D : Set (Ambient 3)} {z x : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hr : 0 < r) (hx : x ∈ Metric.ball z (90*r)) (h : x ∈ D) :
    -(2:ℝ)⁻¹^78*r < M.graph.physicalGap x := by
  have hL : (1+(Certificate.slope:ℝ)) ≤ 4 := by norm_num [Certificate.slope]
  have he := (mul_le_mul_of_nonneg_right hL M.error_nonneg).trans_lt
    (mul_lt_mul_of_pos_left M.error_small (by norm_num : (0:ℝ) < 4))
  have hsmall : 4*smallError = (2:ℝ)⁻¹^78 := by norm_num [smallError]
  rw [← mul_assoc,hsmall] at he
  exact (by linarith only [he] :
    -(2:ℝ)⁻¹^78*r ≤ -(1+(Certificate.slope:ℝ))*M.error).trans_lt ((M.local_gap hr hx).2 h)

theorem LocalGraphChart.continuous_physicalGap {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) : Continuous C.physicalGap := by
  let L : NNReal := ⟨1+(Certificate.slope:ℝ),by norm_num [Certificate.slope]⟩
  apply (show LipschitzWith L C.physicalGap from LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
  rw [Real.dist_eq]
  exact C.physicalGap_change x y

theorem BilateralGraphModel.center_gap {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hr : 0 < r) (hz : z ∈ frontier D) :
    -(1+(Certificate.slope:ℝ))*M.error ≤ M.graph.physicalGap z ∧ M.graph.physicalGap z ≤ 0 := by
  have htest : z ∈ Metric.ball z (90*r) := Metric.mem_ball_self (by positivity)
  refine ⟨?_,le_of_not_gt (fun h => ?_)⟩
  · by_contra! h
    let V := Metric.ball z (90*r) ∩ {x | M.graph.physicalGap x < -(1+(Certificate.slope:ℝ))*M.error}
    have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt M.graph.continuous_physicalGap continuous_const)
    obtain ⟨x,hx,hxV⟩ := (closure_inter_open_nonempty_iff hV).mp ⟨z,frontier_subset_closure hz,htest,h⟩
    exact (not_lt_of_ge hxV.2.le) ((M.local_gap hr hxV.1).2 hx)
  · have hn : z ∉ interior D := hz.2
    rw [hD.interior_eq] at hn
    exact hn ((M.local_gap hr htest).1 h)

noncomputable def LocalGraphChart.verticalShift {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (x : Ambient 3) (d : ℝ) : Ambient 3 :=
  let v := C.chart.chart.symm x
  C.chart.chart (WithLp.toLp 2 (Fin.snoc (dropLast v).ofLp (v.ofLp 2+d/octadicScale C.chart.exponent)))

theorem LocalGraphChart.verticalShift_dist {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (x : Ambient 3) (d : ℝ) :
    dist x (C.verticalShift x d) = |d| := by
  let y := C.chart.chart.symm x
  let w := octadicScale C.chart.exponent
  have hw : 0 < w := octadicScale_pos _
  change dist x (C.chart.chart (atHeight y (y.ofLp 2+d/w))) = _
  have he : C.chart.chart y = x := C.chart.chart.apply_symm_apply x
  rw [← he]
  change dist (C.chart.place y) (C.chart.place (atHeight y (y.ofLp 2+d/w))) = _
  rw [C.chart.dist_place,dist_atHeight]
  change w*|y.ofLp 2-(y.ofLp 2+d/w)| = |d|
  rw [show y.ofLp 2-(y.ofLp 2+d/w) = -(d/w) by ring,abs_neg,abs_div,abs_of_pos hw]
  field_simp [hw.ne']

theorem LocalGraphChart.verticalShift_gap {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (x : Ambient 3) (d : ℝ) :
    C.physicalGap (C.verticalShift x d) = C.physicalGap x+d := by
  let v := C.chart.chart.symm x
  have hshift : C.verticalShift x d =
      C.chart.chart (atHeight v (v.ofLp 2+d/octadicScale C.chart.exponent)) := rfl
  have hw := (octadicScale_pos C.chart.exponent).ne'
  simp only [LocalGraphChart.physicalGap,hshift,Homeomorph.symm_apply_apply,
    atHeight_z,atHeight_xy]
  field_simp [hw]
  ring

private theorem corkscrew_margin :
    (1+(Certificate.slope:ℝ))*smallError < 1/4-(1+(Certificate.slope:ℝ))/8 := by
  norm_num [Certificate.slope,smallError]

/-- The actual two phases have the interior and exterior balls centered
at height `±r/4` along the coarse chart axis and of radius `r/8`. -/
theorem BilateralGraphModel.corkscrews_with_dist {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hz : z ∈ frontier D) (hr : 0 < r) :
    ∃ x y, dist x z = r/4 ∧ dist y z = r/4 ∧
      Metric.ball x (r/8) ⊆ D ∩ Metric.ball z r ∧
      Metric.ball y (r/8) ⊆ (closure D)ᶜ ∩ Metric.ball z r := by
  let k := 1+(Certificate.slope:ℝ)
  have hk : 0 < k := by norm_num [k,Certificate.slope]
  let x := M.graph.verticalShift z (r/4)
  let y := M.graph.verticalShift z (-(r/4))
  have hxd : dist x z = r/4 := by
    rw [dist_comm]
    exact (M.graph.verticalShift_dist z (r/4)).trans (abs_of_pos (by positivity))
  have hyd : dist y z = r/4 := by
    rw [dist_comm]
    exact (M.graph.verticalShift_dist z (-(r/4))).trans (by rw [abs_neg,abs_of_pos (by positivity)])
  have hxin : Metric.ball x (r/8) ⊆ Metric.ball z r := by
    intro u hu
    have h := Metric.mem_ball.mp hu
    exact Metric.mem_ball.mpr ((dist_triangle u x z).trans_lt (by linarith only [h,hxd,hr]))
  have hyin : Metric.ball y (r/8) ⊆ Metric.ball z r := by
    intro u hu
    have h := Metric.mem_ball.mp hu
    exact Metric.mem_ball.mpr ((dist_triangle u y z).trans_lt (by linarith only [h,hyd,hr]))
  have htest : Metric.ball z r ⊆ Metric.ball z (90*r) := Metric.ball_subset_ball (by linarith only [hr])
  have hbudget : k*M.error < r/4-k*(r/8) := by
    have he := mul_lt_mul_of_pos_left M.error_small hk
    have hm0 : k*smallError < 1/4-k/8 := corkscrew_margin
    have hm := mul_lt_mul_of_pos_right hm0 hr
    nlinarith only [he,hm]
  have hcenter := M.center_gap hD hr hz
  change -k*M.error ≤ _ ∧ _ at hcenter
  have hsolid : Metric.ball y (r/8) ⊆ Dᶜ := by
    intro u hu hmem
    have horiginal := (M.local_gap hr (htest (hyin hu))).2 hmem
    have hyGap : M.graph.physicalGap y = M.graph.physicalGap z-r/4 := by
      change M.graph.physicalGap (M.graph.verticalShift z (-(r/4))) = _
      rw [M.graph.verticalShift_gap,sub_eq_add_neg]
    have hd := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hu) hk
    have hab := (abs_le.mp (M.graph.physicalGap_change u y)).2
    change M.graph.physicalGap u-M.graph.physicalGap y ≤ k*dist u y at hab
    change -k*M.error < M.graph.physicalGap u at horiginal
    linarith only [horiginal,hyGap,hd,hab,hcenter.2,hbudget]
  refine ⟨x,y,hxd,hyd,?_,subset_inter (by rw [← interior_compl]; exact Metric.isOpen_ball.subset_interior_iff.mpr hsolid) hyin⟩
  intro u hu
  refine ⟨(M.local_gap hr (htest (hxin hu))).1 ?_,hxin hu⟩
  have hxGap : M.graph.physicalGap x = M.graph.physicalGap z+r/4 := M.graph.verticalShift_gap z (r/4)
  have hd := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hu) hk
  have hab := (abs_le.mp (M.graph.physicalGap_change u x)).1
  change -(k*dist u x) ≤ M.graph.physicalGap u-M.graph.physicalGap x at hab
  linarith only [hxGap,hd,hab,hcenter.1,hbudget]

/-- The interior and exterior corkscrew balls in the actual phases. -/
theorem BilateralGraphModel.corkscrews {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hD : IsOpen D) (hz : z ∈ frontier D) (hr : 0 < r) :
    ∃ x y, Metric.ball x (r/8) ⊆ D ∩ Metric.ball z r ∧
      Metric.ball y (r/8) ⊆ (closure D)ᶜ ∩ Metric.ball z r := by
  obtain ⟨x,y,_,_,hx,hy⟩ := M.corkscrews_with_dist hD hz hr
  exact ⟨x,y,hx,hy⟩

theorem highLabel_one (n : ℕ) : highLabel 1 n := by
  have hquota (j : ℕ) : quota 1 j = j^2 := by
    simp [quota,← Nat.cast_pow]
  have hlow := Nat.sqrt_le' n
  have hhigh := Nat.lt_succ_sqrt' n
  change n < (n.sqrt+1)^2 at hhigh
  change n < n.sqrt^2+(quota 1 (n.sqrt+1)-quota 1 n.sqrt)
  rwa [hquota,hquota,Nat.add_sub_of_le (hlow.trans hhigh.le)]

end ABG4.MixedPhaseGeometry
