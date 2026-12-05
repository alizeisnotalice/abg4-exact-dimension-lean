module

public import ABG4.PhysicalMixedPreGroup
public import ABG4.PhysicalRingBands

@[expose] public section
namespace ABG4.PhysicalMixedFiniteRouting
open Set Metric Filter MeasureTheory Harmonic PhysicalStage PhysicalAge WidthAgeGeometry
  PhysicalMixedLayout PhysicalMixedLongWidth PhysicalMixedPreGroup
  OctadicWhitney OrientedFacetWindows RoundedGenerator OrganizedSites SixFaces
open scoped Topology ENNReal

private theorem ringCell_subset_square {i : Fin 4 × Bool} {x : Ambient 2}
    (hx : x ∈ ringCell i) : x ∈ square (1/2) := by
  obtain ⟨r,b⟩ := i
  obtain ⟨_, hp, hl, hu, _⟩ := hx
  intro j
  apply abs_le.mpr
  fin_cases r <;> fin_cases j <;> simp [ringP, ringQ, xCoord, yCoord] at hp hl hu ⊢ <;>
    constructor <;> linarith only [hp,hl,hu]

private theorem flatFrontier_saturated {y : Ambient 2} (hy : y ∈ frontier flatInterior) :
    ∃ i : Fin 2, |y.ofLp i| = 1/2 := by
  let S := square (1/2)
  have hEq : S = ⋂ i : Fin 2, {x | |x.ofLp i| ≤ (1/2:ℝ)} := by ext; simp [S,square]
  have hS : IsClosed S := hEq.symm ▸
    isClosed_iInter (fun i => isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const)
  have hSub : flatInterior ⊆ S :=
    fun x hx i => (abs_lt.mpr ((flatInterior_iff x).mp hx i)).le
  have hBox : y ∈ S := closure_minimal hSub hS hy.1
  by_contra! h
  apply hy.2
  rw [flatInterior_open.interior_eq,flatInterior_iff]
  exact fun i => abs_lt.mp (lt_of_le_of_ne (hBox i) (h i))

private theorem of_abs_near_outer {x y : Ambient 2} {k : Fin 2} (hy : |y.ofLp k| = 1/2)
    (hxy : dist x y < 1/2-(Certificate.c : ℝ)) : (Certificate.c : ℝ) ≤ |x.ofLp k| := by
  have hh := abs_sub_abs_le_abs_sub (y.ofLp k) (x.ofLp k)
  have hDist := PiLp.dist_apply_le y x k
  rw [Real.dist_eq,dist_comm y x] at hDist
  linarith only [hh,hDist,hy,hxy]

private theorem square_near_outer_in_ring {x : Ambient 2} (hx : x ∈ square (1/2))
    {k : Fin 2} (hk : (Certificate.c : ℝ) ≤ |x.ofLp k|) :
    ∃ i, x ∈ ringCell i := by
  apply exists_ringCell x (abs_le.mp (hx 0)) (abs_le.mp (hx 1))
  have hh (u : ℝ) (hu : (Certificate.c : ℝ) ≤ |u|) :
      u ≤ -(Certificate.c : ℝ) ∨ (Certificate.c : ℝ) ≤ u := by
    rcases le_total u 0 with h|h
    · rw [abs_of_nonpos h] at hu
      exact Or.inl (by linarith only [hu])
    · exact Or.inr (by simpa only [abs_of_nonneg h] using hu)
  fin_cases k
  · exact (hh _ hk).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (hh _ hk))

private theorem outer_in_closure_ring_compl {y : Ambient 2} {k : Fin 2}
    (hy : |y.ofLp k| = 1/2) (i : Fin 4 × Bool) : y ∈ closure (ringCell i)ᶜ := by
  have h : Tendsto (fun (u : ℝ) => u • y) (𝓝[Set.Ioi 1] 1) (𝓝 y) := by
    have hh : Tendsto (fun (u : ℝ) => u • y) (𝓝 1) (𝓝 ((1:ℝ) • y)) :=
      (continuous_id.smul (continuous_const (y := y))).continuousAt
    simpa only [one_smul] using hh.mono_left
      (nhdsWithin_le_nhds : 𝓝[Set.Ioi 1] (1:ℝ) ≤ 𝓝 1)
  refine mem_closure_of_tendsto h ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[Set.Ioi 1] 1, u ∈ Set.Ioi 1)]
    with u hu hCell
  have hb := ringCell_subset_square hCell k
  change |u*y.ofLp k| ≤ 1/2 at hb
  have hu' : 1 < u := hu
  rw [abs_mul,abs_of_pos (by linarith only [hu'] : 0 < u),hy] at hb
  linarith only [hb,hu']

private theorem ring_frontier_distance_inner {x y : Ambient 2} {i : Fin 4 × Bool}
    (hx : x ∈ ringCell i) (hy : y ∈ closure (ringCell i)ᶜ) :
    ∃ z ∈ frontier (ringCell i), dist x z ≤ dist x y := by
  have hne : ringCell i ≠ univ := by
    intro he
    simp [he] at hy
  obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  have hd := infDist_le_dist_of_mem (x := x) hy
  rw [infDist_closure,he] at hd
  exact ⟨z,hz,hd⟩

private theorem ring_frontier_distance_outer {x y : Ambient 2} {i : Fin 4 × Bool}
    (hx : x ∉ ringCell i) (hy : y ∈ ringCell i) :
    infDist x (frontier (ringCell i)) ≤ dist x y := by
  have hne : (ringCell i)ᶜ ≠ univ := by
    intro he
    exact (show y ∉ (ringCell i)ᶜ from not_not_intro hy) (he ▸ mem_univ y)
  obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (show x ∈ (ringCell i)ᶜ from hx) hne
  rw [frontier_compl] at hz
  rw [compl_compl] at he
  exact (infDist_le_dist_of_mem hz).trans (he ▸ infDist_le_dist_of_mem hy)

/-- Low-symbol late children use the same actual ring bands, with the
sharp horizontal Whitney factor 19 and the coarse excursion radius. -/
theorem projected_pre_mem_ring_band_of_flat {D pre : Set (Ambient 3)} (hD : IsOpen D)
    (hPre : pre ⊆ D) (Q : OctadicPlacement) {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    {q : Square} (hq : q ∈ flatCatalog) {j : ℕ} (hj : 3 ≤ j) (hLag : j < q.level)
    (hTerminal : rootObservation D w ∈ Q.chart '' flatWindow q) :
    projectedHit pre Q w ∈ ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∨
    projectedHit pre Q w ∈ ringOuterBand (Certificate.eta : ℝ) := by
  let x := projectedHit pre Q w
  obtain ⟨v,hV,hVeq⟩ := hTerminal
  let z := dropLast v
  have hz : z ∈ square (1/2) := by
    intro i
    have h := flatWindow_subset_parent hq hV i
    change |v.ofLp 2| < (1/5)*(1/2-|z.ofLp i|) at h
    linarith only [h,abs_nonneg (v.ofLp 2)]
  have hPos : 0 ≤ (Certificate.eta : ℝ) := by norm_num [Certificate.eta]
  have hDist := projectedHit_dist_of_success hD hPre Subset.rfl Q hfin hgood
  have hZ : projectedHit D Q w = z := by
    rw [projectedHit,← hVeq,Homeomorph.symm_apply_apply]
  rw [hZ,dist_comm] at hDist
  obtain ⟨y,hy,hyD⟩ := late_square_near_facet_edge hq (by omega : 1 ≤ j) hLag
    (openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hV))
  obtain ⟨i,hY⟩ := flatFrontier_saturated hy
  have hNum : 19*octadicScale j+(Certificate.eta : ℝ) < 1/2-(Certificate.c : ℝ) := by
    have hO := width_antitone hj
    have hn : 19*octadicScale 3+(Certificate.eta : ℝ) < 1/2-(Certificate.c : ℝ) := by
      norm_num [octadicScale,Certificate.eta,Certificate.c,Certificate.a,Certificate.w]
    exact (add_le_add (mul_le_mul_of_nonneg_left hO (by norm_num : (0:ℝ) ≤ 19)) le_rfl).trans_lt hn
  by_cases hx : x ∈ square (1/2)
  · left
    have hXY : dist x y < 19*octadicScale j+(Certificate.eta : ℝ) :=
      (dist_triangle x z y).trans_lt (by linarith only [hDist,hyD])
    obtain ⟨f,hf⟩ := square_near_outer_in_ring hx (of_abs_near_outer hY (hXY.trans hNum))
    obtain ⟨a,ha,hda⟩ := ring_frontier_distance_inner hf (outer_in_closure_ring_compl hY f)
    exact mem_iUnion.mpr ⟨f,hf,mem_iUnion.mpr ⟨⟨a,ha⟩,mem_ball.mpr (hda.trans_lt hXY)⟩⟩
  · right
    have hzD : dist z y < 1/2-(Certificate.c : ℝ) := by linarith only [hyD,hNum,hPos]
    obtain ⟨f,hf⟩ := square_near_outer_in_ring hz (of_abs_near_outer hY hzD)
    have hX : x ∉ ringCell f := fun h => hx (ringCell_subset_square h)
    exact mem_iUnion.mpr ⟨f,hX,(ring_frontier_distance_outer hX hf).trans hDist⟩

/-- The next numbered child supplies its admitted flat square or marked
facet square. This statement covers any number of numbered generations. -/
theorem actual_mixed_finite_lag_position_split {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k n : ℕ)
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k)
    {w : Ambient 2 × Path (Ambient 3)} {j : ℕ} (hj : 3 ≤ j) :
    let D := horizontalRoot (mixedGraft B p)
    let pre := preGroupFluid B p k
    let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    let Q := ((tree tapered p).site n).placement
    exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤ →
    rootStageContinuation pre w ∉ coneExcursion D ((Certificate.eta : ℝ)*octadicScale k) →
    rootObservation D w ∈ mixedTerminalLagAt B p n j →
    projectedHit pre Q w ∈ ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∨
    projectedHit pre Q w ∈ ringOuterBand (Certificate.eta : ℝ) ∨
    (j < 56 ∧ projectedHit pre Q w ∈ square (Certificate.d : ℝ)) ∨
    (j < 56 ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square (Certificate.d : ℝ)) ∨
    (56 ≤ j ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square ((Certificate.a : ℝ)-5*(Certificate.eta : ℝ))) ∨
    (56 ≤ j ∧ projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ)) ∧
      rootObservation D w ∈ lateChildWindows (roundedNodeHeight tapered) Q j) := by
  dsimp only
  intro hFin hGood hLag
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let T := tree tapered p
  let Q := (T.site n).placement
  let D := horizontalRoot (mixedGraft B p)
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hPre : preGroupFluid B p k ⊆ D := preWidth_subset_terminal p (positiveProfile B) L k
  have hQ : Q.exponent = k := (mem_widthSites_iff L k n).mp hn
  have hGood' : rootStageContinuation (preGroupFluid B p k) w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent) := by rw [hQ]; exact hGood
  obtain ⟨_,i,hi,hParent,hAge,hWindow⟩ := hLag
  obtain ⟨a,ha,he⟩ := R.exists_parent_child (R.enumeration i) (R.enumeration_ne_root hi)
  let m := mark h a
  have hm : m.admitted h := mark_admitted h a
  have hmP : T.localPlacement i = m.placement h := by
    change L.localAt (R.enumeration i) = _
    rw [he,L.localAt_extend _ ha]
    rfl
  have hSite : (T.site i).placement = Q.child (m.placement h) := by
    rw [T.site_step hi,show T.parent i = n from hParent,hmP]
  have hExp : (T.site i).placement.exponent = Q.exponent+m.level := by
    rw [hSite]
    change Q.exponent+(m.placement h).exponent = _
    rw [Mark.placement_level]
  change Q.exponent+j < (T.site i).placement.exponent at hAge
  rw [hExp] at hAge
  have hj' : j < m.level := Nat.add_lt_add_iff_left.mp hAge
  change rootObservation D w ∈ (T.site i).placement.chart '' horizontalPyramid at hWindow
  rw [hSite,OctadicPlacement.child_chart_image] at hWindow
  cases hM : m with
  | inl q =>
    rw [hM] at hm hWindow hj'
    obtain hI|hO := projected_pre_mem_ring_band_of_flat hD hPre Q hFin hGood' hm hj hj' hWindow
    · exact Or.inl hI
    · exact Or.inr (Or.inl hO)
  | inr a =>
    obtain ⟨f,q⟩ := a
    rw [hM] at hm hWindow hj'
    change rootObservation D w ∈ Q.chart '' ((windowPlacement h f q).chart '' horizontalPyramid) at hWindow
    rw [← window_eq_placement_image] at hWindow
    have hLate : rootObservation D w ∈ lateChildWindows h Q j := ⟨f,q,hm,hj',hWindow⟩
    have hRoute := coarse_width_lag_position_split L p (positiveProfile B) k n hn h hj B.centralSlope
      hFin hGood hLate
    tauto

theorem actualMixedWidthLag_measurable {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k j : ℕ) : MeasurableSet (actualMixedWidthLag B p k j) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => mixedTerminalLagAt_measurableSet B p n j

/-- The routed event is measured by the exact terminal root experiment. -/
theorem actualMixedWidthLag_rootExperiment {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k j : ℕ) :
    horizontalRootMeasure (mixedGraft B p) (actualMixedWidthLag B p k j) =
      rootExperiment (rootObservation (horizontalRoot (mixedGraft B p)) ⁻¹'
        actualMixedWidthLag B p k j) := by
  let S := actualMixedWidthLag B p k j
  let D := horizontalRoot (mixedGraft B p)
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hS : MeasurableSet S := actualMixedWidthLag_measurable B p k j
  have hSub : S ⊆ horizontalRootPatch (mixedGraft B p) := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨_,hn'⟩ := mem_iUnion.mp hn
    have hFront : x ∈ frontier D := hn'.1.1
    have hWindow : x ∈ siteWindow ((tree tapered p).site n) := hn'.1.2
    refine ⟨horizontalPyramid_subset_openFootprintWindow ((facetIncidence B p).inside_root n hWindow),?_⟩
    change x ∉ D
    exact fun h => hFront.2 (hD.interior_eq.symm ▸ h)
  change horizontalRootMeasure (mixedGraft B p) S = _
  rw [horizontalRootMeasure,Measure.restrict_apply hS,inter_eq_left.mpr hSub,
    Measure.map_apply (measurable_rootObservation hD) hS]

end ABG4.PhysicalMixedFiniteRouting
