module

public import ABG4.PhysicalGroupBranchCollar

@[expose] public section
namespace ABG4.PhysicalGroupExclusion
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces PhysicalGroupCoplanar OrganizedSites
  PhysicalGroupBranchWords PhysicalGroupBranchCollar PhysicalGroupParentBall PhysicalGroupBallGeometry

/-- The permitted comparison radius against an earlier physical width. -/
noncomputable def previousWidthRadius (older current : ℕ) : ℝ :=
  if older < current then 12/5 else 37/50

private theorem previousWidthRadius_le (a b : ℕ) : previousWidthRadius a b ≤ 12/5 := by
  unfold previousWidthRadius
  split <;> norm_num

private theorem chart_dist_center (Q : OctadicPlacement) (x : Ambient 3) :
    dist (Q.chart x) Q.center = octadicScale Q.exponent*dist x 0 := by
  have hCenter : Q.place 0 = Q.center := by simp [OctadicPlacement.place]
  rw [← hCenter]
  exact Q.dist_place x 0

private theorem coplanar_branch_exclusion {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ)
    {base A branch : OctadicPlacement} (hA : Coplanar A) (hBranch : Coplanar branch)
    (hDis : Disjoint (A.chart '' horizontalPyramid) (branch.chart '' horizontalPyramid))
    {w v : (rules (roundedNodeHeight tapered) p).Address}
    (hPrefix : w.val <+: v.val)
    (hW : wordPlacement (roundedNodeHeight tapered) w.val = base.child branch)
    (hm : ((layout (roundedNodeHeight tapered) p).numbered.site
        ((rules (roundedNodeHeight tapered) p).index v)).placement.exponent ≤ base.exponent+A.exponent)
    {y : Ambient 3} (hy : dist y 0 ≤
      previousWidthRadius ((layout (roundedNodeHeight tapered) p).numbered.site
        ((rules (roundedNodeHeight tapered) p).index v)).placement.exponent (base.exponent+A.exponent))
    (hY : y.ofLp 2 ≤ 0) :
    (base.child A).chart y ∉ siteCap p (positiveProfile B)
      ((layout (roundedNodeHeight tapered) p).numbered.site
        ((rules (roundedNodeHeight tapered) p).index v)) := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let e := (L.numbered.site (R.index v)).placement.exponent
  intro hCap
  change (base.child A).place y ∈ _ at hCap
  rw [OctadicPlacement.child_place] at hCap
  have hZ : (A.chart y).ofLp 2 ≤ 0 := by
    rw [coplanar_place_height hA]
    exact mul_nonpos_of_nonneg_of_nonpos (octadicScale_pos _).le hY
  obtain ⟨Q,hQ,hNested,hExp,hCollar⟩ := actual_branch_install_collar B p hBranch hPrefix hW hZ hCap
  have hD := (disjoint_openFootprint hA hBranch hDis).mono_right
    (openFootprint_mono hQ hBranch hNested)
  have hDist := chart_dist_center A y
  have hRad := hy
  change base.exponent+Q.exponent ≤ e at hExp
  change e ≤ base.exponent+A.exponent at hm
  change dist y 0 ≤ previousWidthRadius e (base.exponent+A.exponent) at hRad
  by_cases hS : e < base.exponent+A.exponent
  · have hN : Q.exponent+1 ≤ A.exponent := by omega
    have hM := width_antitone hN
    rw [octadicScale_add Q.exponent 1,show octadicScale 1 = (1/8:ℝ) by norm_num [octadicScale]] at hM
    have hWidth : 8*octadicScale A.exponent ≤ octadicScale Q.exponent := by linarith only [hM]
    have hLower := disjoint_footprints_older_collar_misses_ball hD hWidth hCollar
    rw [hDist] at hLower
    have hh := lt_of_mul_lt_mul_left (by rwa [mul_comm (12/5:ℝ)] at hLower)
      (octadicScale_pos A.exponent).le
    rw [previousWidthRadius,ite_eq_left hS] at hRad
    exact (not_le_of_gt hh) hRad
  · have hN : Q.exponent ≤ A.exponent := by omega
    have hLower := disjoint_footprints_equal_collar_misses_serial_ball hD (width_antitone hN) hCollar
    rw [hDist,mul_comm (37/50:ℝ)] at hLower
    have hh := (mul_lt_mul_iff_right₀ (octadicScale_pos A.exponent)).mp hLower
    rw [previousWidthRadius,ite_eq_right hS] at hRad
    exact (not_le_of_gt hh) hRad

set_option maxHeartbeats 1000000 in
/-- In the actual chronological layout an intervening earlier site
cannot add fluid below the candidate's old plane in its comparison
ball. Strictly older widths allow the radius 12/5. Equal widths allow
37/50. The statement quantifies all addresses and generations. -/
theorem actual_intervening_install_exclusion_of_le {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {n j : ℕ}
    (hParen : (tree tapered p).parent n < j) (hj : j < n)
    {y : Ambient 3} (hBall : y ∈ ball (0 : Ambient 3) (12/5)) (hy : dist y 0 ≤
      previousWidthRadius ((tree tapered p).site j).placement.exponent
        ((tree tapered p).site n).placement.exponent)
    (hY : y.ofLp 2 ≤ 0) :
    ((tree tapered p).site n).placement.chart y ∉
      siteCap p (positiveProfile B) ((tree tapered p).site j) := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let T := tree tapered p
  let w := R.enumeration n
  let v := R.enumeration j
  let u := R.parent w
  let P := (T.site (T.parent n)).placement
  have hn : 0 < n := by omega
  have hw : w ≠ R.root := R.enumeration_ne_root hn
  have hpj : R.index u < j := hParen
  have hNu : ¬ v.val <+: u.val := by
    intro hPre
    have hI := R.index_le_of_prefix hPre
    rw [R.index_enumeration] at hI
    exact (Nat.not_le_of_lt hpj) hI
  by_cases hp : u.val <+: v.val
  swap
  · have H := (geometry B p).windows.incomparable_disjoint hNu hp
    change Disjoint (L.window v) (L.window u) at H
    have hW := (actual_parent_stage_comparison_ball B p hn).1 ⟨y,hBall,rfl⟩
    change (T.site n).placement.chart y ∈ siteWindow (T.site (T.parent n)) at hW
    intro hCap
    apply Set.disjoint_left.mp H ?_ hW
    unfold Layout.window
    rw [R.index_enumeration]
    exact siteCap_subset_window p (positiveProfile B) _ hCap
  obtain ⟨a,ha,hwa⟩ := R.exists_parent_child w hw
  have hvu : v.val ≠ u.val := fun e => hNu (e ▸ List.prefix_refl _)
  obtain ⟨s,hs⟩ := hp
  cases s with
  | nil => exact (hvu (by simpa using hs.symm)).elim
  | cons b s =>
    have hbP : u.val++[b] <+: v.val := ⟨s,by simpa only [List.append_assoc,List.singleton_append] using hs⟩
    obtain ⟨_,hb⟩ := Valid.append_singleton_iff.mp (Valid.of_prefix hbP v.property)
    let v₀ : R.Address := R.extend u hb
    have hV : v₀.val <+: v.val := hbP
    have hab : a ≠ b := by
      intro e
      subst b
      apply (R.intervening_incomparable hParen hj).2
      change w.val <+: v.val
      rw [hwa]
      exact hV
    have hLocal : T.localPlacement n = (mark h a).placement h := by
      change L.localAt w = _
      rw [hwa,L.localAt_extend u ha]
      rfl
    have hTarget : (T.site n).placement = P.child ((mark h a).placement h) := by
      rw [T.site_step hn]
      change P.child (T.localPlacement n) = _
      rw [hLocal]
    have hP : wordPlacement h u.val = P := (sitePlacement_eq_wordPlacement h p u).symm
    have hBranchLoc : wordPlacement h v₀.val = P.child ((mark h b).placement h) := by
      change wordPlacement h (u.val++[b]) = _
      rw [wordPlacement_extend,hP]
    have hEarlier : (T.site j).placement.exponent ≤ (T.site n).placement.exponent :=
      L.physical_exponent_monotone hj.le
    have hAdma := mark_admitted h a
    have hAdmb := mark_admitted h b
    have hDa := (geometry B p).siblings u a b ha hb hab
    change Disjoint (((mark h a).placement h).chart '' horizontalPyramid)
      (((mark h b).placement h).chart '' horizontalPyramid) at hDa
    have hHa : (mark h a).high ↔ highLabel p u.val.length := ha
    have hHb : (mark h b).high ↔ highLabel p u.val.length := hb
    clear hwa
    generalize hMa : mark h a = mA at hAdma hDa hHa hTarget
    generalize hMb : mark h b = mB at hAdmb hDa hHb hBranchLoc
    rcases mA with q | ⟨i,q⟩ <;> rcases mB with r | ⟨i',r⟩
    · let A := intrinsicPlacement flatVertex q
      let Br := intrinsicPlacement flatVertex r
      have hJ : L.numbered.site (R.index v) = T.site j := by
        change L.numbered.site (R.index (R.enumeration j)) = L.numbered.site j
        rw [R.index_enumeration]
      have hM : (L.numbered.site (R.index v)).placement.exponent ≤ P.exponent+A.exponent := by
        have hExp : (T.site n).placement.exponent = P.exponent+A.exponent :=
          congrArg OctadicPlacement.exponent hTarget
        rw [hJ,← hExp]
        exact hEarlier
      change (T.site n).placement.chart y ∉ _
      rw [hTarget,← hJ]
      apply coplanar_branch_exclusion B p
        (coplanar_intrinsic q) (coplanar_intrinsic r) hDa hV hBranchLoc hM _ hY
      have hExp : (T.site n).placement.exponent = P.exponent+A.exponent :=
        congrArg OctadicPlacement.exponent hTarget
      rw [hJ,← hExp]
      exact hy
    · exact (hHa.mpr (hHb.mp trivial)).elim
    · exact (hHb.mpr (hHa.mp trivial)).elim
    · by_cases hI : i = i'
      · subst i'
        let A := intrinsicPlacement 0 q
        let Br := intrinsicPlacement 0 r
        let F := facetPlacement h i
        have hA : Coplanar A := ⟨rfl,by
          change Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter 0 q).ofLp 0 (Fin.last 2) = 0
          exact Fin.snoc_last _ _⟩
        have hBr : Coplanar Br := ⟨rfl,by
          change Fin.snoc (α := fun _ : Fin 3 => ℝ) (squareCenter 0 r).ofLp 0 (Fin.last 2) = 0
          exact Fin.snoc_last _ _⟩
        change (T.site n).placement = P.child (windowPlacement h i q) at hTarget
        change wordPlacement h v₀.val = P.child (windowPlacement h i r) at hBranchLoc
        rw [← facetPlacement_child h i q,← child_assoc] at hTarget
        rw [← facetPlacement_child h i r,← child_assoc] at hBranchLoc
        change Disjoint ((windowPlacement h i q).chart '' horizontalPyramid)
          ((windowPlacement h i r).chart '' horizontalPyramid) at hDa
        rw [← facetPlacement_child h i q,← facetPlacement_child h i r,
          OctadicPlacement.child_chart_image,OctadicPlacement.child_chart_image] at hDa
        have hDis : Disjoint (A.chart '' horizontalPyramid) (Br.chart '' horizontalPyramid) := by
          apply Set.disjoint_left.mpr
          exact fun z hz hz' => Set.disjoint_left.mp hDa ⟨z,hz,rfl⟩ ⟨z,hz',rfl⟩
        have hJ : L.numbered.site (R.index v) = T.site j := by
          change L.numbered.site (R.index (R.enumeration j)) = L.numbered.site j
          rw [R.index_enumeration]
        have hM : (L.numbered.site (R.index v)).placement.exponent ≤ (P.child F).exponent+A.exponent := by
          have hExp : (T.site n).placement.exponent = (P.child F).exponent+A.exponent :=
            congrArg OctadicPlacement.exponent hTarget
          rw [hJ,← hExp]
          exact hEarlier
        change (T.site n).placement.chart y ∉ _
        rw [hTarget,← hJ]
        apply coplanar_branch_exclusion B p hA hBr hDis hV hBranchLoc hM _ hY
        have hExp : (T.site n).placement.exponent = (P.child F).exponent+A.exponent :=
          congrArg OctadicPlacement.exponent hTarget
        rw [hJ,← hExp]
        exact hy
      · let A := windowPlacement h i q
        let Br := windowPlacement h i' r
        intro hCap
        have hSub := (geometry B p).windows.nested_of_prefix (u := v₀) (v := v) hV
        change L.window v ⊆ L.window v₀ at hSub
        have hJ : L.numbered.site (R.index v) = T.site j := by
          change L.numbered.site (R.index (R.enumeration j)) = L.numbered.site j
          rw [R.index_enumeration]
        have hIn : (T.site n).placement.chart y ∈ L.window v := by
          unfold Layout.window
          rw [hJ]
          exact siteCap_subset_window p (positiveProfile B) _ hCap
        have hz := hSub hIn
        unfold Layout.window siteWindow at hz
        rw [sitePlacement_eq_wordPlacement,hBranchLoc,OctadicPlacement.child_chart_image,hTarget] at hz
        change (P.child A).place y ∈ P.chart '' (Br.chart '' horizontalPyramid) at hz
        rw [OctadicPlacement.child_place] at hz
        obtain ⟨z,hz,he⟩ := hz
        change P.chart z = P.chart (A.chart y) at he
        rw [P.chart.injective he,← window_eq_placement_image] at hz
        have hSide := window_projects_inside h i' hAdmb (marked_slope_of_central h B.centralSlope i') hz
        have hBallA : A.chart y ∈ ball A.center ((12/5:ℝ)*octadicScale q.level) := by
          rw [mem_ball,chart_dist_center,mul_comm (12/5:ℝ)]
          exact mul_lt_mul_of_pos_left (mem_ball.mp hBall) (octadicScale_pos _)
        have hOther := marked_comparison_ball_projects_inside h i hAdma
          (marked_slope_of_central h B.centralSlope i) hBallA
        exact Set.disjoint_left.mp (marked_interiors_disjoint hI) hOther hSide

/-- The open-ball form of chronological install exclusion. -/
theorem actual_intervening_install_exclusion {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {n j : ℕ}
    (hParen : (tree tapered p).parent n < j) (hj : j < n)
    {y : Ambient 3} (hy : y ∈ ball (0 : Ambient 3)
      (previousWidthRadius ((tree tapered p).site j).placement.exponent
        ((tree tapered p).site n).placement.exponent))
    (hY : y.ofLp 2 ≤ 0) :
    ((tree tapered p).site n).placement.chart y ∉
      siteCap p (positiveProfile B) ((tree tapered p).site j) :=
  actual_intervening_install_exclusion_of_le B p hParen hj
    (ball_subset_ball (previousWidthRadius_le _ _) hy) (mem_ball.mp hy).le hY

end ABG4.PhysicalGroupExclusion
