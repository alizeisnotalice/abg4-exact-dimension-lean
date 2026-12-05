module

public import ABG4.PhysicalMixedHarnack
public import ABG4.PhysicalApertureLower
public import ABG4.WidthAgeGeometry

@[expose] public section
namespace ABG4.PhysicalMixedLongWidth
open Set Metric MeasureTheory Harmonic PhysicalStage SixFaces PhysicalMixedLayout
  RoundedGenerator OctadicWhitney OrganizedSites PhysicalAge WidthAgeGeometry
  PhysicalLongLag PhysicalMixedHarnack
open scoped ENNReal

private theorem flatBoundary_eq_outer {y : Ambient 2} (hy : y ∈ frontier flatInterior) :
    (∀ i : Fin 2, |y.ofLp i| ≤ 1/2) ∧ ∃ i : Fin 2, |y.ofLp i| = 1/2 := by
  let S : Set (Ambient 2) := ⋂ i : Fin 2, {x | |x.ofLp i| ≤ (1/2:ℝ)}
  have hS : IsClosed S := isClosed_iInter fun i =>
    isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hSub : flatInterior ⊆ S := fun x hx => mem_iInter.mpr fun i =>
    (abs_lt.mpr ((flatInterior_iff x).mp hx i)).le
  have hyS : ∀ i : Fin 2, |y.ofLp i| ≤ 1/2 :=
    mem_iInter.mp (closure_minimal hSub hS hy.1)
  refine ⟨hyS,?_⟩
  by_contra! h
  apply hy.2
  rw [flatInterior_open.interior_eq,flatInterior_iff]
  exact fun i => abs_lt.mp (lt_of_le_of_ne (hyS i) (h i))

private theorem outerSide_on_markedRing {y : Ambient 2} (r : Fin 4)
    (hy : ringP r y = 1/2) (hq : |ringQ r y| ≤ 1/2) :
    y ∈ frontier (markedCell (.inr (r,true))) := by
  change y ∈ frontier (ringCell (r,true))
  have hC : (Certificate.c:ℝ) < 1/2 := by norm_num [Certificate.c, Certificate.a, Certificate.w]
  have hD : ringDiagonal r y = ringQ r y-1/2 := by
    rw [ringDiagonal,hy]
    have hne := (sub_pos.mpr hC).ne'
    rw [div_mul_cancel₀ _ hne]
    ring
  have hQ := abs_le.mp hq
  refine ⟨subset_closure ?_,?_⟩
  · change (Certificate.c:ℝ) ≤ ringP r y ∧ ringP r y ≤ 1/2 ∧
      -ringP r y ≤ ringQ r y ∧ ringQ r y ≤ ringP r y ∧ ringDiagonal r y ≤ 0
    rw [hy,hD]
    exact ⟨hC.le,le_rfl,hQ.1,hQ.2,sub_nonpos.mpr hQ.2⟩
  · intro h
    have h' := (OrientedFacetWindows.ringInterior_strict h).2.1
    rw [hy] at h'
    exact (lt_irrefl _) h'

/-- The low-symbol flat square has its four edges on outer sides of the
marked annular triangles, even though its Whitney catalog is different. -/
theorem flatBoundary_mem_markedRing {y : Ambient 2} (hy : y ∈ frontier flatInterior) :
    ∃ r : Fin 4, y ∈ frontier (markedCell (.inr (r,true))) := by
  obtain ⟨hBox,i,hi⟩ := flatBoundary_eq_outer hy
  have h₀ := hBox 0
  have h₁ := hBox 1
  have hCases (x : ℝ) (hx : |x| = 1/2) : x = 1/2 ∨ x = -(1/2:ℝ) := by
    by_cases h : 0 ≤ x
    · exact Or.inl (by simpa only [abs_of_nonneg h] using hx)
    · rw [abs_of_neg (lt_of_not_ge h)] at hx
      exact Or.inr (by linarith)
  fin_cases i
  · rcases hCases _ hi with h|h
    · exact ⟨0,outerSide_on_markedRing 0 (by simpa [ringP,xCoord] using h)
        (by simpa [ringQ,yCoord] using h₁)⟩
    · change y.ofLp 0 = -(1/2:ℝ) at h
      exact ⟨2,outerSide_on_markedRing 2 (by simp [ringP,xCoord,h])
        (by simpa [ringQ,yCoord] using h₁)⟩
  · rcases hCases _ hi with h|h
    · exact ⟨1,outerSide_on_markedRing 1 (by simpa [ringP,yCoord] using h)
        (by simpa [ringQ,xCoord] using h₀)⟩
    · change y.ofLp 1 = -(1/2:ℝ) at h
      exact ⟨3,outerSide_on_markedRing 3 (by simp [ringP,yCoord,h])
        (by simpa [ringQ,xCoord] using h₀)⟩

private theorem distance_to_plane (x : Ambient 3) (y : Ambient 2) :
    dist x (planeEmbed y) ≤ |x.ofLp 2|+dist (dropLast x) y := by
  have hCoords (p : Ambient 2) (i : Fin 2) : (planeEmbed p).ofLp i.castSucc = p.ofLp i := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) p.ofLp 0 i.castSucc = _
    exact Fin.snoc_castSucc _ _ _
  have hHeight (p : Ambient 2) : (planeEmbed p).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) p.ofLp 0 (Fin.last 2) = _
    exact Fin.snoc_last _ _
  have hVert : dist x (planeEmbed (dropLast x)) = |x.ofLp 2| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_castSucc, Fin.sum_univ_two]
    simp only [hCoords,Real.dist_eq]
    change |x.ofLp 0-x.ofLp 0|^2+|x.ofLp 1-x.ofLp 1|^2+|x.ofLp 2-0|^2 = _
    simp
  have hPlane : dist (planeEmbed (dropLast x)) (planeEmbed y) = dist (dropLast x) y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 (dropLast x),Fin.sum_univ_castSucc]
    simp [hCoords,hHeight]
  exact (dist_triangle x (planeEmbed (dropLast x)) (planeEmbed y)).trans_eq
    (by rw [hVert,hPlane])

theorem flatWindow_subset_markedEdgeNear (h : NodeIndex → ℝ) (Q : OctadicPlacement)
    {q : Square} (hq : q ∈ flatCatalog) {j : ℕ} (hj : 1 ≤ j) (hlag : j < q.level) :
    Q.chart '' flatWindow q ⊆ markedEdgeNear h Q j := by
  rintro _ ⟨x,hx,rfl⟩
  have hxProj := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hx)
  obtain ⟨y,hy,hNear⟩ := late_square_near_facet_edge hq hj hlag hxProj
  obtain ⟨r,hr⟩ := flatBoundary_mem_markedRing hy
  refine ⟨.inr (r,true),y,hr,?_⟩
  have hLift : graphLift (markedHeight h (.inr (r,true))) y = planeEmbed y := rfl
  rw [hLift,show Q.chart x = Q.place x from rfl,Q.dist_place,mul_comm (25*octadicScale j),
    mul_lt_mul_iff_right₀ (octadicScale_pos _)]
  have hH := intrinsicWindow_height hx
  have hW : octadicScale q.level ≤ octadicScale j := width_antitone hlag.le
  exact (distance_to_plane x y).trans_lt (by linarith only [hH,hNear,hW,octadicScale_pos j])

private theorem mixedLocalMark (tapered : Ambient 2 → ℝ) (p : ℝ) {i : ℕ} (hi : 0 < i) :
    ∃ m : Mark, m.admitted (roundedNodeHeight tapered) ∧
      (tree tapered p).localPlacement i = m.placement (roundedNodeHeight tapered) := by
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  obtain ⟨a, ha, he⟩ := R.exists_parent_child (R.enumeration i) (R.enumeration_ne_root hi)
  refine ⟨mark h a,mark_admitted h a,?_⟩
  change L.localAt (R.enumeration i) = _
  rw [he,L.localAt_extend _ ha]
  rfl

/-- This tests the actual numbered site's next child, including the low
flat symbol. No surrogate high-catalog membership is assumed. -/
theorem mixed_child_window_subset_markedEdgeNear (tapered : Ambient 2 → ℝ) (p : ℝ)
    (n i : ℕ) (hi : 0 < i) (hParent : (tree tapered p).parent i = n)
    {j : ℕ} (hj : 1 ≤ j)
    (hLag : ((tree tapered p).site n).placement.exponent+j < ((tree tapered p).site i).placement.exponent) :
    siteWindow ((tree tapered p).site i) ⊆
      markedEdgeNear (roundedNodeHeight tapered) ((tree tapered p).site n).placement j := by
  let h := roundedNodeHeight tapered
  let T := tree tapered p
  let Q := (T.site n).placement
  obtain ⟨m,hm,hmP⟩ := mixedLocalMark tapered p hi
  have hSite : (T.site i).placement = Q.child (m.placement h) := by
    rw [T.site_step hi,show T.parent i = n from hParent,show T.localPlacement i = m.placement h from hmP]
  have hExp : (T.site i).placement.exponent = Q.exponent+m.level := by
    rw [hSite]
    change Q.exponent+(m.placement h).exponent = _
    rw [Mark.placement_level]
  change Q.exponent+j < (T.site i).placement.exponent at hLag
  rw [hExp] at hLag
  have hj' : j < m.level := Nat.add_lt_add_iff_left.mp hLag
  change (T.site i).placement.chart '' horizontalPyramid ⊆ markedEdgeNear h Q j
  rw [hSite,OctadicPlacement.child_chart_image]
  rcases m with q | ⟨f,q⟩
  · exact flatWindow_subset_markedEdgeNear h Q hm hj hj'
  · change Q.chart '' ((OrientedFacetWindows.windowPlacement h f q).chart '' horizontalPyramid) ⊆ _
    rw [← OrientedFacetWindows.window_eq_placement_image]
    have hSub : Q.chart '' OrientedFacetWindows.window h f q ⊆ lateChildWindows h Q j :=
      fun _ hx => ⟨f,q,hm,hj',hx⟩
    exact hSub.trans (lateChildWindows_subset_markedEdgeNear h Q hj)

/-- Terminal hits in a numbered site and in its actual next child's
window, with relative width exponent strictly greater than the age. -/
noncomputable def mixedTerminalLagAt {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n j : ℕ) : Set (Ambient 3) :=
  let T := tree tapered p
  (frontier (horizontalRoot (mixedGraft B p)) ∩ siteWindow (T.site n)) ∩
    {x | ∃ i : ℕ, 0 < i ∧ T.parent i = n ∧
      (T.site n).placement.exponent+j < (T.site i).placement.exponent ∧ x ∈ siteWindow (T.site i)}

theorem mixedTerminalLagAt_measurableSet {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n j : ℕ) :
    MeasurableSet (mixedTerminalLagAt B p n j) := by
  let T := tree tapered p
  have hopen (i : ℕ) : IsOpen (siteWindow (T.site i)) :=
    (T.site i).placement.chart.isOpenMap _ isOpen_horizontalPyramid
  have hEq : {x : Ambient 3 | ∃ i : ℕ, 0 < i ∧ T.parent i = n ∧
      (T.site n).placement.exponent+j < (T.site i).placement.exponent ∧ x ∈ siteWindow (T.site i)} =
      ⋃ i : {i : ℕ // 0 < i ∧ T.parent i = n ∧
        (T.site n).placement.exponent+j < (T.site i).placement.exponent}, siteWindow (T.site i.val) := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,Subtype.exists]
    tauto
  unfold mixedTerminalLagAt
  exact MeasurableSet.inter (isClosed_frontier.measurableSet.inter (hopen n).measurableSet)
    (hEq.symm ▸ MeasurableSet.iUnion fun i => (hopen i.val).measurableSet)

/-- Actual long-age site charge for either symbol. The central aperture
exists in the true limiting boundary, its lower flux is proved, and the
physical corkscrew used for both comparisons is the same. -/
theorem actual_mixed_numbered_long_site_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) {j : ℕ} (hj : 4 ≤ j) :
    (horizontalRootMeasure (mixedGraft B p)).real (mixedTerminalLagAt B p n j) ≤
      (2:ℝ)^6000*(Certificate.theta : ℝ)^((j-4)/24)*
        (horizontalRootMeasure (mixedGraft B p)).real (siteWindow ((tree tapered p).site n)) := by
  let T := tree tapered p
  let G := mixedGraft B p
  let D := horizontalRoot G
  let Q := (T.site n).placement
  let t := octadicScale Q.exponent
  let h := roundedNodeHeight tapered
  have ht : 0 < t := octadicScale_pos _
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hG : G ⊆ horizontalPyramid := (mixedGraft_topology B p).1
  obtain ⟨z,hz,hzQ,_,hLower⟩ := actual_mixed_site_aperture_lower B p n
  have hCenter : dist Q.center z ≤ 4*t := by
    rw [dist_comm]
    exact hzQ.trans (by linarith)
  let screw := mixedInteriorCorkscrew B p z (t/40)
  let v := planarFluxPotential D screw
  have hV : 0 ≤ v := planarFluxPotential_nonneg hD subset_union_left
    (horizontalRoot_bounded_below hG) _
  have hLower' : t/640*v ≤ (horizontalRootMeasure G).real (siteWindow (T.site n)) :=
    hLower screw (mixedInteriorCorkscrew_spec B p hz (by positivity)).1.le
  have hCar := actual_mixed_long_carleson_aperture B p Q.center z hz ht hCenter
  have hCont := continuous_rootProfile_of_exteriorCorkscrews hG hD (actual_mixed_hasExteriorCorkscrews B p)
  have hDc : Dᶜ.Nonempty := by
    refine ⟨horizontalLayer (-1) (0 : Ambient 2),?_⟩
    intro hIn
    have hh := horizontalRoot_bounded_below hG _ hIn
    change -(1/10:ℝ) ≤ (-1:ℝ) at hh
    norm_num at hh
  have hSlope (f : TriangleIndex) (x : Ambient 2) (hx : x ∈ triangleCell f)
      (y : Ambient 2) (hy : y ∈ triangleCell f) :
      |(roundedProfile tapered B.nonpos B.support).height x -
        (roundedProfile tapered B.nonpos B.support).height y| ≤ (13/16:ℝ)*dist x y := by
    rw [roundedProfile_height_triangle tapered B.nonpos B.support hx,
      roundedProfile_height_triangle tapered B.nonpos B.support hy]
    simpa [Certificate.slope,markedHeight,profileAffineHeight] using B.centralSlope f x y
  let curves := roundedProfileGroupedCurves_of_triangle_slopes Q tapered B.nonpos B.support hSlope
  have hLate : mixedTerminalLagAt B p n j ⊆
      (frontier D ∩ closedBall Q.center (4*t)) ∩ markedEdgeNear h Q j := by
    rintro x ⟨⟨hx,hn⟩,i,hi,hParent,hLag,hxC⟩
    refine ⟨⟨hx,mem_closedBall.mpr ?_⟩,
      mixed_child_window_subset_markedEdgeNear tapered p n i hi hParent (by omega) hLag hxC⟩
    exact (mem_ball.mp (siteWindow_subset_center_ball _ hn)).le.trans (by linarith)
  refine physical_long_marked_edge_charge hG hD hDc hCont curves hj hLate
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) hV) hV hCar le_rfl hLower' ?_ ?_
  · intro x _
    exact upperFluxCutoff_nonempty x _ (mul_pos (by norm_num) (mul_pos (octadicScale_pos _) ht))
  · intro x hx k _
    apply actual_mixed_shellCone B p hx.1
    unfold shellRadius longScale octadicScale
    positivity

/-- All actual sites at one width, including both symbols and all valid
generations. Each site is charged against its disjoint physical window. -/
noncomputable def actualMixedWidthLag {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k j : ℕ) : Set (Ambient 3) :=
  ⋃ n ∈ widthSites (layout (roundedNodeHeight tapered) p) k, mixedTerminalLagAt B p n j

theorem actual_mixed_long_width_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) {j : ℕ} (hj : 4 ≤ j) :
    let G := mixedGraft B p
    horizontalRootMeasure G (actualMixedWidthLag B p k j) ≤
      horizontalRootMeasure G univ * ((2:ℝ≥0∞)^6000 *
        (ENNReal.ofReal (Certificate.theta : ℝ))^((j-4)/24)) := by
  dsimp only
  let L := layout (roundedNodeHeight tapered) p
  let W := widthSites L k
  let ι := {i : ℕ // i ∈ W}
  let T := tree tapered p
  let lag (i : ι) := mixedTerminalLagAt B p i.val j
  let aperture (i : ι) := siteWindow (T.site i.val)
  refine physical_long_width_charge_measure (j := j) lag aperture ?_ ?_ ?_ ?_
  · intro i
    exact ((T.site i.val).placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet
  · intro a b hab
    exact widthSites_windows_disjoint L (geometry B p) a.property b.property
      (fun e => hab (Subtype.ext e))
  · rintro x hx
    obtain ⟨i, h⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hx'⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  · intro i
    exact actual_mixed_numbered_long_site_charge B p i.val hj

end ABG4.PhysicalMixedLongWidth
