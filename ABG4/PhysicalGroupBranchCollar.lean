module

public import ABG4.PhysicalGroupBranchWords

@[expose] public section
namespace ABG4.PhysicalGroupBranchCollar
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces PhysicalGroupCoplanar OrganizedSites
  PhysicalGroupBranchWords

private theorem pull_relative_window {A B C : OctadicPlacement}
    (h : (C.child A).chart '' horizontalPyramid ⊆ (C.child B).chart '' horizontalPyramid) :
    A.chart '' horizontalPyramid ⊆ B.chart '' horizontalPyramid := by
  rw [OctadicPlacement.child_chart_image,OctadicPlacement.child_chart_image] at h
  intro z hz
  obtain ⟨y,hy,he⟩ := h ⟨z,hz,rfl⟩
  exact C.chart.injective he ▸ hy

/-- For an actual site's cap below the old plane, follow its coplanar
branch to either that site or the parent of its first central child.
One of these actual ancestors contains the point in its literal collar.
Its reference-frame width is at least the installed site's width. -/
theorem actual_branch_install_collar {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ)
    {base branch : OctadicPlacement} (hBranch : Coplanar branch)
    {w v : (rules (roundedNodeHeight tapered) p).Address}
    (hPrefix : w.val <+: v.val)
    (hW : wordPlacement (roundedNodeHeight tapered) w.val = base.child branch)
    {z : Ambient 3} (hZ : z.ofLp 2 ≤ 0)
    (hCap : base.chart z ∈ siteCap p (positiveProfile B)
      ((layout (roundedNodeHeight tapered) p).numbered.site
        ((rules (roundedNodeHeight tapered) p).index v))) :
    ∃ Q : OctadicPlacement, Coplanar Q ∧
      Q.chart '' horizontalPyramid ⊆ branch.chart '' horizontalPyramid ∧
      base.exponent+Q.exponent ≤
        ((layout (roundedNodeHeight tapered) p).numbered.site
          ((rules (roundedNodeHeight tapered) p).index v)).placement.exponent ∧
      ∀ j : Fin 2, |(dropLast z).ofLp j-(dropLast Q.center).ofLp j| ≤
        (Certificate.c:ℝ)*octadicScale Q.exponent := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let G := geometry B p
  obtain ⟨s,hs⟩ := hPrefix
  have hRel (q : R.Address) (u : Word (count h)) (he : q.val = w.val++u) :
      (L.numbered.site (R.index q)).placement = base.child (branch.child (wordPlacement h u)) := by
    rw [sitePlacement_eq_wordPlacement,he,wordPlacement_append,hW,child_assoc]
  have hNested (q : R.Address) (u : Word (count h)) (he : q.val = w.val++u) :
      (branch.child (wordPlacement h u)).chart '' horizontalPyramid ⊆ branch.chart '' horizontalPyramid := by
    have hp : w.val <+: q.val := ⟨u,he.symm⟩
    have hSub := G.windows.nested_of_prefix (u := w) (v := q) hp
    change L.window q ⊆ L.window w at hSub
    unfold Layout.window siteWindow at hSub
    rw [hRel q u he,sitePlacement_eq_wordPlacement,hW] at hSub
    exact pull_relative_window hSub
  rcases first_central_or_coplanar h s with hNo | ⟨u,y,a,he,hClean,hTurn⟩
  · let Q := branch.child (wordPlacement h s)
    have hQ : Coplanar Q := coplanar_child hBranch (wordPlacement_coplanar h s hNo)
    refine ⟨Q,hQ,hNested v s hs.symm,?_,?_⟩
    · rw [hRel v s hs.symm]
      exact le_rfl
    have hz : z ∈ Q.chart '' graphCap (profileAt p (positiveProfile B) (L.numbered.site (R.index v)).generation) := by
      change base.chart z ∈ (L.numbered.site (R.index v)).placement.chart '' _ at hCap
      rw [hRel v s hs.symm,OctadicPlacement.child_chart_image] at hCap
      obtain ⟨x,hx,hEq⟩ := hCap
      exact base.chart.injective hEq ▸ hx
    exact fun j => (coplanar_install_inside_collar B p _ hQ hz hZ j).le
  · have hV : v.val = (w.val++u)++[a]++y := by
      calc
        v.val = w.val++s := hs.symm
        _ = _ := by rw [he]; simp only [List.append_assoc]
    have hPref : (w.val++u)++[a] <+: v.val := ⟨y,hV.symm⟩
    obtain ⟨hU,ha⟩ := Valid.append_singleton_iff.mp (Valid.of_prefix hPref v.property)
    let q : R.Address := ⟨w.val++u,hU⟩
    let r : R.Address := R.extend q ha
    let Q := branch.child (wordPlacement h u)
    have hQ : Coplanar Q := coplanar_child hBranch (wordPlacement_coplanar h u hClean)
    refine ⟨Q,hQ,hNested q u rfl,?_,?_⟩
    · have hP : q.val <+: v.val := ⟨[a]++y,by rw [← List.append_assoc]; exact hV.symm⟩
      have hL := level_le_of_prefix hP
      rw [← (L.site_metrics q).1,← (L.site_metrics v).1,hRel q u rfl] at hL
      exact hL
    obtain ⟨i,m,hMark⟩ := hTurn
    have hm := mark_admitted h a
    rw [hMark] at hm
    have hWindow := G.windows.nested_of_prefix (u := r) (v := v) hPref
    change L.window v ⊆ L.window r at hWindow
    have hIn := hWindow (siteCap_subset_window p (positiveProfile B) _ hCap)
    rw [L.window_extend q ha,hRel q u rfl,OctadicPlacement.child_chart_image] at hIn
    have hC : L.childChart q.val a = windowPlacement h (.inl i) m := by
      change (mark h a).placement h = _
      rw [hMark]
      rfl
    rw [hC,← window_eq_placement_image] at hIn
    have hz : z ∈ Q.chart '' window h (.inl i) m := by
      change base.chart z ∈ base.chart '' (Q.chart '' window h (.inl i) m) at hIn
      obtain ⟨x,hx,heq⟩ := hIn
      exact base.chart.injective heq ▸ hx
    exact fun j => (coplanar_central_window_inside_collar h i hm (B.centralSlope i) hQ hz j).le

end ABG4.PhysicalGroupBranchCollar
