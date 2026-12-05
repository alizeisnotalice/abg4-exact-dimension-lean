module

public import ABG4.PhysicalMixedLayout
public import ABG4.FlatRate
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open Set Harmonic ABG4.PhysicalStage ABG4.RoundedGenerator ABG4.SixFaces

namespace ABG4.OctadicWhitney

/-- The first coarser ancestor of a maximal square fails the clearance
test once it has an admissible level. Its width is eight child widths. -/
theorem maximal_sq_dist_compl {origin : Ambient 2} {V : Set (Ambient 2)} {q : Square}
    (hq : Maximal origin V q) (hlevel : 2 ≤ q.level) {x : Ambient 2}
    (hx : x ∈ closedSquare origin q) :
    ∃ y ∉ V, dist x y < 160 * octadicScale q.level := by
  let k := q.level - 1
  have hk : k < q.level := by dsimp [k]; omega
  have hk₁ : 1 ≤ k := by dsimp [k]; omega
  have hfail : ¬ ∀ z ∈ closedSquare origin (ancestor q k), ∀ y ∉ V,
      10 * Real.sqrt 3 * octadicScale k ≤ dist z y :=
    fun h => hq.2 k hk ⟨hk₁,h⟩
  push Not at hfail
  obtain ⟨z,hz,y,hy,hzy⟩ := hfail
  have hdiam := dist_le_diameter (closedSquare_subset_ancestor origin hk.le hx) hz
  change dist x z ≤ Real.sqrt 2 * octadicScale k at hdiam
  have hwidth : octadicScale k = 8 * octadicScale q.level := by
    have h := scaleFactor_mul_width hk.le
    have hk' : q.level - k = 1 := by dsimp [k]; omega
    norm_num [scaleFactor,hk'] at h
    exact h.symm
  have h₂ : Real.sqrt 2 ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    norm_num [Real.sq_sqrt]
  have h₃ : Real.sqrt 3 ≤ (7:ℝ)/4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    norm_num [Real.sq_sqrt]
  refine ⟨y,hy,?_⟩
  calc
    dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
    _ < Real.sqrt 2 * octadicScale k + 10 * Real.sqrt 3 * octadicScale k :=
      add_lt_add_of_le_of_lt hdiam hzy
    _ ≤ (2 + 10 * ((7:ℝ)/4)) * octadicScale k := by
      rw [add_mul]
      gcongr <;> exact (octadicScale_pos k).le
    _ < 160 * octadicScale q.level := by
      rw [hwidth]
      linarith [octadicScale_pos q.level]

/-- The same ball meets the boundary of the open facet. -/
theorem maximal_sq_dist_frontier {origin : Ambient 2} {V : Set (Ambient 2)} {q : Square}
    (hq : Maximal origin V q) (hlevel : 2 ≤ q.level) (hV : IsOpen V) {x : Ambient 2}
    (hx : x ∈ closedSquare origin q) :
    ∃ y ∈ frontier V, dist x y < 160 * octadicScale q.level := by
  obtain ⟨z,hz,hdz⟩ := maximal_sq_dist_compl hq hlevel hx
  let r := 160 * octadicScale q.level
  have hr : 0 < r := mul_pos (by norm_num) (octadicScale_pos _)
  have hxV := hq.1.subset hx
  have hzball : z ∈ Metric.ball x r := by rwa [Metric.mem_ball,dist_comm]
  by_contra! hnone
  have hs : closure V ∩ Metric.ball x r ⊆ V := by
    rintro y ⟨hy,hball⟩
    by_contra hyV
    have hyF : y ∈ frontier V := by
      rw [frontier,hV.interior_eq]
      exact ⟨hy,hyV⟩
    exact (not_lt_of_ge (hnone y hyF)) (by rwa [Metric.mem_ball,dist_comm] at hball)
  exact hz (Metric.isPreconnected_ball.subset_of_closure_inter_subset hV
    ⟨x,Metric.mem_ball_self hr,hxV⟩ hs hzball)

end ABG4.OctadicWhitney

namespace ABG4.OrientedFacetWindows

open OctadicWhitney

/-- The center of an oriented Whitney child is close to the graph of the
boundary of its actual marked triangle. -/
theorem catalog_center_near_marked_frontier (h : NodeIndex → ℝ) (i : FacetIndex)
    {q : Square} (hq : q ∈ catalog h i) (hlevel : 2 ≤ q.level) :
    ∃ b ∈ frontier (markedCell i),
      dist (windowPlacement h i q).center (graphLift (markedHeight h i) b) <
        160 * octadicScale q.level := by
  let e := planarChart (markedHeight h i) (firstVertex i)
  obtain ⟨z,hz,hd⟩ := maximal_sq_dist_frontier hq hlevel (normalizedInterior_open h i)
    (openSquare_subset_closedSquare _ _ (squareCenter_mem_open 0 q))
  have he : e z ∈ frontier (interior (markedCell i)) := by
    change z ∈ e ⁻¹' frontier (interior (markedCell i))
    rw [e.preimage_frontier]
    exact hz
  refine ⟨e z,frontier_interior_subset he,?_⟩
  change dist (frameAt (markedHeight h i) (firstVertex i) (planeEmbed (squareCenter 0 q)))
    (graphLift (markedHeight h i) (e z)) < _
  rw [← frame_aligned (markedHeight h i) (firstVertex i) z,
    (frameAt_isometry _ _).dist_eq,FlatRate.isometry_planeEmbed.dist_eq]
  exact hd

end ABG4.OrientedFacetWindows

namespace ABG4.PhysicalMixedLayout

open OctadicWhitney

/-- The boundary of the facet supporting a local child. For the high
symbol this is the affine lift of the boundary of its marked triangle. -/
noncomputable def Mark.facetEdge (h : NodeIndex → ℝ) : Mark → Set (Ambient 3)
  | .inl _ => planeEmbed '' frontier flatInterior
  | .inr (i,_) => graphLift (markedHeight h i) '' frontier (markedCell i)

/-- The center of any admitted child of level at least two is within
160 child widths of its supporting facet boundary in parent coordinates. -/
theorem Mark.center_near_facetEdge {h : NodeIndex → ℝ} {m : Mark}
    (hm : m.admitted h) (hlevel : 2 ≤ m.level) :
    ∃ y ∈ m.facetEdge h, dist (m.placement h).center y <
      160 * octadicScale m.level := by
  rcases m with q | ⟨i,q⟩
  · have hq : Maximal flatVertex flatInterior q := hm
    obtain ⟨z,hz,hd⟩ := maximal_sq_dist_frontier hq hlevel flatInterior_open
      (openSquare_subset_closedSquare _ _ (squareCenter_mem_open flatVertex q))
    refine ⟨planeEmbed z,⟨z,hz,rfl⟩,?_⟩
    change dist (planeEmbed (squareCenter flatVertex q)) (planeEmbed z) < _
    rwa [FlatRate.isometry_planeEmbed.dist_eq]
  · obtain ⟨b,hb,hd⟩ := OrientedFacetWindows.catalog_center_near_marked_frontier h i hm hlevel
    exact ⟨graphLift (markedHeight h i) b,⟨b,hb,rfl⟩,hd⟩

private theorem norm_le_one_of_mem_pyramid {x : Ambient 3} (hx : x ∈ horizontalPyramid) :
    ‖x‖ ≤ 1 := by
  have hTangential (j : Fin 2) : |x.ofLp j.castSucc| ≤ 1/2 := by
    have hj := hx j
    linarith [abs_nonneg (x.ofLp 2)]
  have hVertical : |x.ofLp 2| ≤ 1/10 := by
    have h := hx 0
    linarith [abs_nonneg (x.ofLp (0 : Fin 2).castSucc)]
  have hsquare {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
  have h0 : (x.ofLp (0 : Fin 3)) ^ 2 ≤ (1/2:ℝ)^2 := hsquare (hTangential 0)
  have h1 : (x.ofLp (1 : Fin 3)) ^ 2 ≤ (1/2:ℝ)^2 := hsquare (hTangential 1)
  have h2 := hsquare hVertical
  apply (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  linarith only [h0,h1,h2]

/-- One point of the facet boundary is within 161 child widths of every
point of the child window after physical placement in the parent chart. -/
theorem Mark.placed_window_near_facetEdge {h : NodeIndex → ℝ} {m : Mark}
    (hm : m.admitted h) (hlevel : 2 ≤ m.level) (parent : OctadicPlacement) :
    ∃ y ∈ parent.chart '' m.facetEdge h,
      ∀ x ∈ (parent.child (m.placement h)).chart '' horizontalPyramid,
        dist x y < 161 * octadicScale (parent.child (m.placement h)).exponent := by
  obtain ⟨b,hb,hd⟩ := Mark.center_near_facetEdge hm hlevel
  let s := m.placement h
  refine ⟨parent.chart b,⟨b,hb,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hc : s.place 0 = s.center := by simp [OctadicPlacement.place]
  have hwin : dist (s.place v) s.center ≤ octadicScale m.level := by
    rw [← hc,OctadicPlacement.dist_place,dist_zero_right,Mark.placement_level]
    exact mul_le_of_le_one_right (octadicScale_pos _).le (norm_le_one_of_mem_pyramid hv)
  have hlocal : dist (s.place v) b < 161 * octadicScale m.level := by
    have htri := dist_triangle (s.place v) s.center b
    change dist s.center b < _ at hd
    linarith only [htri,hwin,hd]
  change dist ((parent.child s).place v) (parent.place b) <
    161 * octadicScale (parent.exponent + s.exponent)
  rw [OctadicPlacement.child_place,OctadicPlacement.dist_place,octadicScale_add,
    Mark.placement_level,mul_left_comm 161]
  exact mul_lt_mul_of_pos_left hlocal (octadicScale_pos _)

open OrganizedSites

/-- The edge estimate applies to the actual installed window indexed by an
allowed extension in the rounded mixed tree. -/
theorem child_window_near_parent_facetEdge (tapered : Ambient 2 → ℝ) (p : ℝ)
    (w : (rules (roundedNodeHeight tapered) p).Address)
    {a : Label (count (roundedNodeHeight tapered))}
    (ha : (rules (roundedNodeHeight tapered) p).allowed w.val a) (hsmall : 1 ≤ a.1) :
    let h := roundedNodeHeight tapered
    let R := rules h p
    let parent := (tree tapered p).site (R.index w)
    let child := (tree tapered p).site (R.index (R.extend w ha))
    ∃ y ∈ parent.placement.chart '' (mark h a).facetEdge h,
      ∀ x ∈ siteWindow child, dist x y < 161 * octadicScale child.placement.exponent := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  dsimp only
  change ∃ y ∈ (L.numbered.site (R.index w)).placement.chart '' (mark h a).facetEdge h,
    ∀ x ∈ siteWindow (L.numbered.site (R.index (R.extend w ha))),
      dist x y < 161 * octadicScale (L.numbered.site (R.index (R.extend w ha))).placement.exponent
  rw [L.numbered_site_extend _ ha]
  have hlevel : 2 ≤ (mark h a).level := by rw [mark_level]; omega
  exact Mark.placed_window_near_facetEdge (mark_admitted h a) hlevel
    (L.numbered.site (R.index w)).placement

end ABG4.PhysicalMixedLayout
