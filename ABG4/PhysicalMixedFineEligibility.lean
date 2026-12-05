module

public import ABG4.PhysicalMixedDeepAge

@[expose] public section
namespace ABG4.PhysicalMixedFineEligibility
open Set Filter Metric MeasureTheory Harmonic PhysicalStage PhysicalAge PhysicalMixedLayout
  PhysicalMixedPreGroup PhysicalMixedFiniteAge PhysicalMixedDeepAge PhysicalMixedLongWidth
  WidthAgeGeometry RoundedGenerator OctadicWhitney OrganizedSites SixFaces OrientedFacetWindows
open scoped Topology ENNReal

private theorem actualChild_mark {tapered : Ambient 2 → ℝ}
    (p : ℝ) {i n : ℕ} (hi : 0 < i) (hParent : (tree tapered p).parent i = n) :
    let h := roundedNodeHeight tapered
    let T := tree tapered p
    ∃ m : Mark, m.admitted h ∧ (m.high ↔ highLabel p (T.site n).generation) ∧
      (T.site i).placement = (T.site n).placement.child (m.placement h) := by
  dsimp only
  let h := roundedNodeHeight tapered
  let T := tree tapered p
  let R := rules h p
  let L := layout h p
  obtain ⟨a,ha,he⟩ := R.exists_parent_child (R.enumeration i) (R.enumeration_ne_root hi)
  let m := mark h a
  have hI : R.index (R.parent (R.enumeration i)) = n := hParent
  have hG : (T.site n).generation = (R.parent (R.enumeration i)).val.length := by
    have h := (L.site_metrics (R.parent (R.enumeration i))).2
    change (T.site (R.index (R.parent (R.enumeration i)))).generation = _ at h
    simpa only [hI] using h
  have hm : T.localPlacement i = m.placement h := by
    change L.localAt (R.enumeration i) = _
    rw [he,L.localAt_extend _ ha]
    rfl
  refine ⟨m,mark_admitted h a,?_ ,?_⟩
  · rw [hG]
    exact ha
  · rw [T.site_step hi,show T.parent i = n from hParent,hm]

private theorem flatBoundary_saturated {y : Ambient 2} (hy : y ∈ frontier flatInterior) :
    ∃ i : Fin 2, |y.ofLp i| = 1/2 := by
  let S := ⋂ i : Fin 2, {x : Ambient 2 | |x.ofLp i| ≤ (1/2:ℝ)}
  have hS : IsClosed S := isClosed_iInter fun i =>
    isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hSub : flatInterior ⊆ S := fun x hx => mem_iInter.mpr fun i =>
    (abs_lt.mpr ((flatInterior_iff x).mp hx i)).le
  have hBox : ∀ i : Fin 2, |y.ofLp i| ≤ 1/2 := mem_iInter.mp (closure_minimal hSub hS hy.1)
  by_contra! h
  apply hy.2
  rw [flatInterior_open.interior_eq,flatInterior_iff]
  exact fun i => abs_lt.mp (lt_of_le_of_ne (hBox i) (h i))

private theorem flatWindow_late_outer_projection {q : Square} (hq : q ∈ flatCatalog)
    {j : ℕ} (hj : 1 ≤ j) (hLag : j < q.level) {z : Ambient 3} (hz : z ∈ flatWindow q) :
    ∃ i : Fin 2, (1/2:ℝ)-19*octadicScale j < |(dropLast z).ofLp i| := by
  obtain ⟨y,hy,hd⟩ := late_square_near_facet_edge hq hj hLag
    (openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hz))
  obtain ⟨i,hI⟩ := flatBoundary_saturated hy
  refine ⟨i,?_⟩
  have hh := abs_sub_abs_le_abs_sub (y.ofLp i) (dropLast z |>.ofLp i)
  have hDist := PiLp.dist_apply_le y (dropLast z) i
  rw [Real.dist_eq,dist_comm y] at hDist
  linarith only [hh,hDist,hI,hd]

/-- A deep post-site branch cannot be produced at a low-symbol site.
A low actual child is too close to the outer square, by the literal
Whitney bound, even after paying both coarse observation displacements. -/
theorem ae_deepPostAgeEvent_high {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n j : ℕ) :
    ∀ᵐ w ∂rootExperiment, w ∈ deepPostAgeEvent B p n j →
      highLabel p ((tree tapered p).site n).generation := by
  let L := layout (roundedNodeHeight tapered) p
  let T := tree tapered p
  let Q := (T.site n).placement
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  let pre := preGroupFluid B p Q.exponent
  let D := horizontalRoot (mixedGraft B p)
  let η := (Certificate.eta : ℝ)
  let r := η*octadicScale Q.exponent
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hPre : pre ⊆ post := preWidth_at_site_subset_post p (positiveProfile B) L n
  have hPostSub : post ⊆ D := by
    rw [show D = ⋃ m, fluidStage p (positiveProfile B) T.site m from (fluidStage_union _ _ _).symm]
    exact subset_iUnion (fun m => fluidStage p (positiveProfile B) T.site m) (n+1)
  filter_upwards [rootExit_finite hD (horizontalRoot_bounded_below (mixedGraft_topology B p).1)]
    with w hFin hMem
  by_cases hj : 56 ≤ j
  · rw [deepPostAgeEvent,ite_eq_left hj] at hMem
    have hActual : rootObservation D w ∈ mixedTerminalLagAt B p n j := hMem.1.1.1
    have hDeep : projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*η) := hMem.1.2
    have hGood : rootStageContinuation pre w ∉ coneExcursion D r := hMem.2
    obtain ⟨_,i,hi,hParent,hWidth,hChild⟩ := hActual
    obtain ⟨m,hm,hHigh,hPlacement⟩ := actualChild_mark p hi hParent
    by_cases hh : m.high
    · exact hHigh.mp hh
    cases hM : m with
    | inr a =>
      have hh' : m.high := by rw [hM]; trivial
      exact False.elim (hh hh')
    | inl q =>
      have hCat : q ∈ flatCatalog := by
        rw [hM] at hm
        exact hm
      have hPlace : (T.site i).placement = Q.child (Mark.placement (roundedNodeHeight tapered) (.inl q)) :=
        by simpa only [hM] using hPlacement
      have hRel : j < q.level := by
        change Q.exponent+j < (T.site i).placement.exponent at hWidth
        rw [hPlace] at hWidth
        change Q.exponent+j < Q.exponent+q.level at hWidth
        omega
      change rootObservation D w ∈ (T.site i).placement.chart '' horizontalPyramid at hChild
      rw [hPlace,OctadicPlacement.child_chart_image] at hChild
      change rootObservation D w ∈ Q.chart '' flatWindow q at hChild
      obtain ⟨z,hZ,he⟩ := hChild
      obtain ⟨f,hOut⟩ := flatWindow_late_outer_projection hCat (by omega : 1 ≤ j) hRel hZ
      have hP : projectedHit D Q w = dropLast z := by rw [projectedHit,← he,Homeomorph.symm_apply_apply]
      have hA := projectedHit_dist_of_success hD hPre hPostSub Q hFin hGood
      have hB := projectedHit_dist_of_success hD (hPre.trans hPostSub) Subset.rfl Q hFin hGood
      have hDist : dist (projectedHit D Q w) (projectedHit post Q w) ≤ 2*η := by
        rw [dist_comm] at hA
        exact (dist_triangle _ (projectedHit pre Q w) _).trans (by linarith only [hA,hB])
      have hd := (PiLp.dist_apply_le (projectedHit D Q w) (projectedHit post Q w) f).trans hDist
      rw [Real.dist_eq,hP] at hd
      have hCoord := abs_sub_abs_le_abs_sub ((dropLast z).ofLp f) ((projectedHit post Q w).ofLp f)
      have hCore := hDeep f
      have hBound : 19*octadicScale j ≤ 19*octadicScale 3 :=
        mul_le_mul_of_nonneg_left (width_antitone (by omega : 3 ≤ j)) (by norm_num)
      have hn : 19*octadicScale 3 < 1/2-(Certificate.a:ℝ) := by norm_num [octadicScale,Certificate.a]
      exact False.elim (by linarith only [hCoord,hd,hCore,hOut,hBound,hn])
  · rw [deepPostAgeEvent,ite_eq_right hj] at hMem
    exact hMem.elim

noncomputable def deepSiteOpen {tapered : Ambient 2 → ℝ}
    (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  let s := (tree tapered p).site n
  siteWindow s ∩
    ⋂ i : Fin 2, {x | |(dropLast (s.placement.chart.symm x)).ofLp i| <
      (Certificate.a : ℝ)-(Certificate.eta : ℝ)}

private theorem deepSiteOpen_isOpen {tapered : Ambient 2 → ℝ} (p : ℝ) (n : ℕ) :
    IsOpen (deepSiteOpen (tapered := tapered) p n) := by
  let s := (tree tapered p).site n
  refine (s.placement.chart.isOpenMap _ isOpen_horizontalPyramid).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const)
  exact (((PiLp.continuous_apply 2 _ i).comp (continuous_dropLast 2)).comp
    s.placement.chart.symm.continuous).abs

private theorem deepPostPatch_subset_deepSiteOpen {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) : deepPostPatch B p n ⊆ deepSiteOpen (tapered := tapered) p n := by
  intro x hx
  obtain ⟨z,⟨hP,hDrop,_⟩,rfl⟩ := hx
  refine ⟨⟨z,hP,rfl⟩,mem_iInter.mpr fun i => ?_⟩
  let Q := ((tree tapered p).site n).placement
  change |(dropLast (Q.chart.symm (Q.chart z))).ofLp i| < _
  rw [Q.chart.symm_apply_apply]
  have hη : 0 < (Certificate.eta : ℝ) := by norm_num [Certificate.eta]
  exact (hDrop i).trans_lt (by linarith only [hη])

private theorem phase_unchanged_on_avoiding_windows {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {m n : ℕ} (hmn : m ≤ n) {S : Set (Ambient 3)}
    (h : ∀ j, m ≤ j → j < n → Disjoint (siteWindow ((tree tapered p).site j)) S) :
    fluidStage p (positiveProfile B) (tree tapered p).site n ∩ S =
      fluidStage p (positiveProfile B) (tree tapered p).site m ∩ S := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hn := h n hmn (Nat.lt_succ_self n)
    have hd := hn.mono_left (siteCap_subset_window p (positiveProfile B) ((tree tapered p).site n))
    rw [fluidStage_succ,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,union_empty]
    exact ih (fun j hj hlt => h j hj (hlt.trans (Nat.lt_succ_self n)))

private theorem deepSite_avoids_before_fine_width {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n i : ℕ)
    (hHigh : highLabel p ((tree tapered p).site n).generation)
    (hni : n < i)
    (hWidth : ((tree tapered p).site i).placement.exponent <
      ((tree tapered p).site n).placement.exponent+53) :
    Disjoint (siteWindow ((tree tapered p).site i)) (deepSiteOpen (tapered := tapered) p n) := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let T := tree tapered p
  let u := R.enumeration n
  let v := R.enumeration i
  let Q := (T.site n).placement
  have hn : R.index u = n := R.index_enumeration n
  have hi : R.index v = i := R.index_enumeration i
  have hNot : ¬ v.val <+: u.val := by
    intro hvu
    have hLe := R.index_le_of_prefix hvu
    exact (not_le_of_gt hni) (by rwa [hn,hi] at hLe)
  by_cases hp : u.val <+: v.val
  · have hlt : u.val.length < v.val.length := by
      apply lt_of_le_of_ne hp.length_le
      intro he
      have hEq : u = v := Subtype.ext (hp.eq_of_length he)
      exact hni.ne (hn.symm.trans ((congrArg R.index hEq).trans hi))
    let a := v.val.get ⟨u.val.length,hlt⟩
    have haPref : u.val ++ [a] <+: v.val := List.concat_get_prefix hp hlt
    have ha : R.allowed u.val a := (Valid.append_singleton_iff.mp
      (Valid.of_prefix haPref v.property)).2
    let w := R.extend u ha
    let m := mark h a
    have hm : m.admitted h := mark_admitted h a
    have hN : (T.site n).generation = u.val.length := by
      have he := (L.site_metrics u).2
      change (T.site (R.index u)).generation = _ at he
      rwa [hn] at he
    have hmHigh : m.high := by
      apply (show m.high ↔ highLabel p u.val.length from ha).mpr
      rwa [← hN]
    have hPlacement : (T.site (R.index w)).placement = Q.child (m.placement h) := by
      have hStep := L.numbered_site_extend u ha
      have hh := congrArg Site.placement hStep
      change (T.site (R.index w)).placement = (T.site (R.index u)).placement.child (m.placement h) at hh
      rwa [hn] at hh
    have hSub : siteWindow (T.site i) ⊆ siteWindow (T.site (R.index w)) := by
      have hh := (geometry B p).windows.nested_of_prefix (u := w) (v := v) haPref
      change siteWindow (T.site (R.index v)) ⊆ siteWindow (T.site (R.index w)) at hh
      rwa [hi] at hh
    have htBound : (T.site (R.index w)).placement.exponent ≤ (T.site i).placement.exponent := by
      have hW := (L.site_metrics w).1
      have hV := (L.site_metrics v).1
      change (T.site (R.index w)).placement.exponent = _ at hW
      change (T.site (R.index v)).placement.exponent = _ at hV
      rw [hi] at hV
      rw [hW,hV]
      exact level_le_of_prefix haPref
    cases hM : m with
    | inl q =>
      rw [hM] at hmHigh
      exact False.elim hmHigh
    | inr z =>
      obtain ⟨f,q⟩ := z
      rw [hM] at hm hPlacement
      cases f with
      | inl f =>
        have hcat : q ∈ catalog h (.inl f) := hm
        have hSmall := central_catalog_width_le h f hcat (B.centralSlope f)
        have hk : q.level < 53 := by
          have hExp : (T.site (R.index w)).placement.exponent = Q.exponent+q.level := by
            rw [hPlacement]
            rfl
          rw [hExp] at htBound
          have hL : (T.site i).placement.exponent < Q.exponent+53 := hWidth
          omega
        have hScale := width_antitone (show q.level ≤ 52 by omega)
        have hNum : 3*(Certificate.tau : ℝ) < octadicScale 52 := by
          norm_num [octadicScale,Certificate.tau,Certificate.eps,Certificate.delta]
        exact False.elim ((not_lt_of_ge (hScale.trans hSmall)) hNum)
      | inr f =>
        apply Set.disjoint_left.mpr
        intro x hx hxD
        have hX := hSub hx
        change x ∈ (T.site (R.index w)).placement.chart '' horizontalPyramid at hX
        rw [hPlacement,OctadicPlacement.child_chart_image] at hX
        change x ∈ Q.chart '' ((windowPlacement h (.inr f) q).chart '' horizontalPyramid) at hX
        rw [← window_eq_placement_image] at hX
        obtain ⟨y,hy,rfl⟩ := hX
        have hIn := window_projects_inside h (.inr f) (show q ∈ catalog h (.inr f) from hm)
          (ring_slope h f) hy
        have hl : (Certificate.c : ℝ) ≤ ringP f.1 (dropLast y) := (interior_subset hIn).1
        have hh : ∀ j : Fin 2, |(dropLast y).ofLp j| < (Certificate.a : ℝ)-(Certificate.eta : ℝ) := by
          intro j
          have hj := mem_iInter.mp hxD.2 j
          change |(dropLast (Q.chart.symm (Q.chart y))).ofLp j| < _ at hj
          simpa only [Q.chart.symm_apply_apply] using hj
        have hl' : ringP f.1 (dropLast y) <
            (Certificate.a : ℝ)-(Certificate.eta : ℝ) := by
          have h0 := abs_lt.mp (hh 0)
          have h1 := abs_lt.mp (hh 1)
          obtain ⟨r,b⟩ := f
          fin_cases r <;> simp [ringP,xCoord,yCoord] at ⊢ <;> linarith only [h0.1,h0.2,h1.1,h1.2]
        have hConst : (Certificate.a : ℝ)-(Certificate.eta : ℝ) ≤ (Certificate.c : ℝ) := by
          norm_num [Certificate.a,Certificate.c,Certificate.eta,Certificate.w]
        exact (not_lt_of_ge (hConst.trans hl)) hl'
  · have hD := (geometry B p).windows.incomparable_disjoint hp hNot
    change Disjoint (siteWindow (T.site (R.index u))) (siteWindow (T.site (R.index v))) at hD
    rw [hn,hi] at hD
    exact hD.symm.mono_right inter_subset_left

/-- The actual deep graph of a high site is unchanged up to the first
width at which a child on its fine mesh can be installed. -/
theorem deepSite_near_terminal {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hHigh : highLabel p ((tree tapered p).site n).generation)
    {z : Ambient 3} (hz : z ∈ deepSiteOpen (tapered := tapered) p n)
    (hFront : z ∈ frontier (fluidStage p (positiveProfile B) (tree tapered p).site (n+1))) :
    ∃ c ∈ frontier (horizontalRoot (mixedGraft B p)),
      dist z c ≤ (MixedPhaseGeometry.H₀+MixedPhaseGeometry.H₀/7)*(Certificate.tau : ℝ)*
        octadicScale ((tree tapered p).site n).placement.exponent := by
  let T := tree tapered p
  let L := layout (roundedNodeHeight tapered) p
  let d := (T.site n).placement.exponent
  let k := d+53
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  let pre := preGroupFluid B p k
  let V := deepSiteOpen (tapered := tapered) p n
  have hm : n+1 ≤ widthStart L k :=
    Nat.succ_le_of_lt ((lt_widthStart_iff L k n).mpr (show d < k by dsimp [k]; omega))
  have he : pre ∩ V = post ∩ V := by
    apply phase_unchanged_on_avoiding_windows B p hm
    intro i hi hlt
    exact deepSite_avoids_before_fine_width B p n i hHigh (by omega)
      ((lt_widthStart_iff L k i).mp hlt)
  have ho := deepSiteOpen_isOpen (tapered := tapered) p n
  have hv := hz
  have hp := fluidStage_open p (positiveProfile B) T.site (n+1)
  have hpre := preGroup_isOpen B p k
  have hzpre : z ∈ frontier pre := by
    refine ⟨?_,?_⟩
    · apply closure_mono inter_subset_left
      rw [he]
      apply _root_.mem_closure_iff.mpr
      intro O hO hZO
      obtain ⟨x,⟨hxO,hxV⟩,hxPost⟩ :=
        _root_.mem_closure_iff.mp hFront.1 (O ∩ V) (hO.inter ho) ⟨hZO,hv⟩
      exact ⟨x,hxO,hxPost,hxV⟩
    · rw [hpre.interior_eq]
      intro hx
      have hh : z ∈ post ∩ V := he ▸ ⟨hx,hv⟩
      exact hFront.2 (hp.interior_eq.symm ▸ hh.1)
  have hD := (mixedGraft_topology B p).2.2.2.1
  obtain ⟨c,hc,he⟩ := ((preGroup_to_terminal_phases B p k).frontiers hpre hD).2 z hzpre
  refine ⟨c,hc, he.trans ?_⟩
  have hτ : octadicScale 53 = (Certificate.tau : ℝ) := by
    norm_num [octadicScale,Certificate.tau,Certificate.eps,Certificate.delta]
  rw [show k = d+53 from rfl,octadicScale_add,hτ]
  change _ ≤ (MixedPhaseGeometry.H₀+MixedPhaseGeometry.H₀/7)*(Certificate.tau : ℝ)*octadicScale d
  ring_nf
  rfl

/-- Every actual post-site point in the fine chart has the translated
cone required by the fine-age flux theorem, with the prescribed radius. -/
theorem actual_high_near_fine_cone {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hHigh : highLabel p ((tree tapered p).site n).generation)
    {x : Ambient 3} (hx : x ∈ deepSiteOpen (tapered := tapered) p n)
    (hFront : x ∈ frontier (fluidStage p (positiveProfile B) (tree tapered p).site (n+1))) :
    let t := octadicScale ((tree tapered p).site n).placement.exponent
    NearTranslatedCone (horizontalRoot (mixedGraft B p)) ((Certificate.rho : ℝ)*t)
      (20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ)*t) x := by
  dsimp only
  let t := octadicScale ((tree tapered p).site n).placement.exponent
  let r := (Certificate.rho : ℝ)*t
  have ht : 0 < t := octadicScale_pos _
  have hr : 0 < r := mul_pos (by norm_num [Certificate.rho]) ht
  obtain ⟨c,hc,hxc⟩ := deepSite_near_terminal B p n hHigh hx hFront
  obtain ⟨a,ha,L,hca,hCone⟩ := PhysicalLongLag.actual_mixed_shellCone_exact_apex B p hc hr
  refine ⟨c,hc,a,ha,L,?_,?_,hCone⟩
  · have h : (MixedPhaseGeometry.H₀+MixedPhaseGeometry.H₀/7)*(Certificate.tau : ℝ) ≤
        20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ) := by
      norm_num [MixedPhaseGeometry.H₀,Certificate.eps,Certificate.tau,Certificate.delta]
    exact hxc.trans (mul_le_mul_of_nonneg_right h ht.le)
  · rw [hca]
    have he : (2:ℝ)⁻¹^78 ≤ octadicScale 24/2 := by norm_num [octadicScale]
    exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)

noncomputable def actualFineEligible {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  deepPostPatch B p n ∩ frontier (fluidStage p (positiveProfile B) (tree tapered p).site (n+1))

theorem measurableSet_actualFineEligible {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) : MeasurableSet (actualFineEligible B p n) := by
  let s := (tree tapered p).site n
  let P := profileAt p (positiveProfile B) s.generation
  have hH := P.continuous_height.comp (continuous_dropLast 2)
  have hZ := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hD := (continuous_dropLast 2).measurable
    (WidthAgeFlux.measurableSet_square ((Certificate.a:ℝ)-2*(Certificate.eta:ℝ)))
  have h : MeasurableSet {z : Ambient 3 | z ∈ horizontalPyramid ∧
      dropLast z ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ)) ∧ P.height (dropLast z) = z.ofLp 2} :=
    isOpen_horizontalPyramid.measurableSet.inter (hD.inter (isClosed_eq hH hZ).measurableSet)
  unfold actualFineEligible deepPostPatch
  exact (s.placement.chart.toMeasurableEquiv.measurableSet_image.mpr h).inter
    isClosed_frontier.measurableSet

/-- The actual high site's post-stage deep excursion has the same exact
theta charge at radius rho times site width. Its eligibility consists
only of the observed post-stage point. -/
theorem actual_fine_excursion_charge {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hHigh : highLabel p ((tree tapered p).site n).generation) :
    let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    let r := (Certificate.rho : ℝ)*octadicScale ((tree tapered p).site n).placement.exponent
    rootExperiment ((rootObservation post ⁻¹' actualFineEligible B p n) ∩
      (rootStageContinuation post ⁻¹' coneExcursion (horizontalRoot (mixedGraft B p)) r)) ≤
      ENNReal.ofReal (Certificate.theta : ℝ)*rootExperiment
        (rootObservation post ⁻¹' actualFineEligible B p n) := by
  dsimp only
  let d := ((tree tapered p).site n).placement.exponent
  let r := (Certificate.rho : ℝ)*octadicScale d
  let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
  have hD := (mixedGraft_topology B p).2.2.2.1
  have hPost : IsOpen post := fluidStage_open _ _ _ _
  have hR : 0 < r := mul_pos (by norm_num [Certificate.rho]) (octadicScale_pos d)
  have hBelow : ∀ x ∈ post, -(1/10:ℝ) ≤ x.ofLp 2 :=
    horizontalRoot_bounded_below (graftStage_subset_horizontalPyramid p (positiveProfile B)
      (tree tapered p).site (facetIncidence B p).inside_root (n+1))
  apply root_cone_excursion_charge hD hPost hBelow (measurableSet_actualFineEligible B p n) hR
  intro x hx
  obtain ⟨c,hc,hxc⟩ := deepSite_near_terminal B p n hHigh (deepPostPatch_subset_deepSiteOpen B p n hx.1) hx.2
  have hxc' : dist x c ≤ r/4*octadicScale 24 := hxc.trans (by
    have hh : (MixedPhaseGeometry.H₀+MixedPhaseGeometry.H₀/7)*(Certificate.tau : ℝ) ≤
        (Certificate.rho : ℝ)/4*octadicScale 24 := by
      norm_num [MixedPhaseGeometry.H₀,Certificate.eps,Certificate.rho,Certificate.tau,
        Certificate.delta,octadicScale]
    calc
      _ ≤ ((Certificate.rho : ℝ)/4*octadicScale 24)*octadicScale d :=
        mul_le_mul_of_nonneg_right hh (octadicScale_pos _).le
      _ = _ := by dsimp [r]; ring)
  obtain ⟨a,ha,L,hca,hCone⟩ := PhysicalLongLag.actual_mixed_shellCone B p hc
    (show 0 < 3*r/4 by linarith)
  refine ⟨a,ha,L,?_,?_⟩
  · nlinarith only [dist_triangle x c a,hxc',hca]
  · rintro z ⟨hz,hza⟩
    apply hCone
    refine ⟨hz,mem_ball.mpr ?_⟩
    rw [dist_comm c a] at hca
    have hca' : dist a c ≤ r/4 := hca.trans
      (by have hh : octadicScale 24 ≤ (1/3:ℝ) := by norm_num [octadicScale]
          nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*r/4 by positivity)])
    linarith only [dist_triangle z a c,mem_ball.mp hza,hca']

end ABG4.PhysicalMixedFineEligibility
