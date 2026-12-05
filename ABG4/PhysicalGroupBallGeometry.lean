module

public import ABG4.PhysicalMixedPreGroup
public import ABG4.OrientedFacetWindows

@[expose] public section
namespace ABG4.PhysicalGroupBallGeometry
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces

private theorem disjoint_squares_have_gap {origin : Ambient 2} {q r : Square}
    (h : Disjoint (openSquare origin q) (openSquare origin r)) :
    ∃ i : Fin 2, upper origin q i ≤ lower origin r i ∨ upper origin r i ≤ lower origin q i := by
  by_contra! hGap
  let x : Ambient 2 := WithLp.toLp 2 (fun i =>
    (max (lower origin q i) (lower origin r i)+min (upper origin q i) (upper origin r i))/2)
  have hInterior (i : Fin 2) :
      max (lower origin q i) (lower origin r i) < min (upper origin q i) (upper origin r i) := by
    have hq : lower origin q i < upper origin q i := by
      rw [upper_eq_lower_add_width]
      exact lt_add_of_pos_right _ (octadicScale_pos _)
    have hr : lower origin r i < upper origin r i := by
      rw [upper_eq_lower_add_width]
      exact lt_add_of_pos_right _ (octadicScale_pos _)
    exact lt_min (max_lt hq (hGap i).1) (max_lt (hGap i).2 hr)
  have hxLo (i : Fin 2) : max (lower origin q i) (lower origin r i) < x.ofLp i := by
    change _ < (_ + _) / 2
    linarith only [hInterior i]
  have hxHi (i : Fin 2) : x.ofLp i < min (upper origin q i) (upper origin r i) := by
    change (_ + _) / 2 < _
    linarith only [hInterior i]
  exact Set.disjoint_left.mp h
    (fun i => ⟨(le_max_left _ _).trans_lt (hxLo i),(hxHi i).trans_le (min_le_left _ _)⟩ : x ∈ openSquare origin q)
    (fun i => ⟨(le_max_right _ _).trans_lt (hxLo i),(hxHi i).trans_le (min_le_right _ _)⟩ : x ∈ openSquare origin r)

/-- Separation of a fine Whitney center from a concentric inward collar
of a different, coplanar Whitney square. The collar may include the
normal overhang of descendants if it is bounded by the given margin. -/
theorem coplanar_collar_dist {origin : Ambient 2} {q r : Square}
    (h : Disjoint (openSquare origin q) (openSquare origin r)) {A : ℝ} {y : Ambient 2}
    (hy : ∀ i : Fin 2, |y.ofLp i-(squareCenter origin r).ofLp i| ≤ A*octadicScale r.level) :
    octadicScale q.level/2+(1/2-A)*octadicScale r.level ≤ dist y (squareCenter origin q) := by
  obtain ⟨i,hGap⟩ := disjoint_squares_have_gap h
  have hD := PiLp.dist_apply_le y (squareCenter origin q) i
  rw [Real.dist_eq] at hD
  have hY := abs_le.mp (hy i)
  have hc (s : Square) : (squareCenter origin s).ofLp i = lower origin s i+octadicScale s.level/2 := rfl
  rw [hc q] at hD
  rw [hc r] at hY
  rcases hGap with hQr | hRq
  · rw [upper_eq_lower_add_width] at hQr
    have hLow := le_abs_self (y.ofLp i-(lower origin q i+octadicScale q.level/2))
    linarith only [hQr,hY.1,hD,hLow]
  · rw [upper_eq_lower_add_width] at hRq
    have hLow := neg_le_abs (y.ofLp i-(lower origin q i+octadicScale q.level/2))
    linarith only [hRq,hY.2,hD,hLow]

theorem coplanar_r42_collar_misses_comparison_ball {origin : Ambient 2} {q r : Square}
    (h : Disjoint (openSquare origin q) (openSquare origin r))
    (hWidth : 8*octadicScale q.level ≤ octadicScale r.level) {y : Ambient 2}
    (hy : ∀ i : Fin 2, |y.ofLp i-(squareCenter origin r).ofLp i| ≤
      ((Certificate.c:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ))*octadicScale r.level) :
    (12/5:ℝ)*octadicScale q.level < dist y (squareCenter origin q) := by
  have hc : (19/80:ℝ) < 1/2-((Certificate.c:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ)) := by
    norm_num [Certificate.c,Certificate.a,Certificate.w,Certificate.b,Certificate.tau,
      Certificate.eps,Certificate.delta]
  have hStrict := mul_lt_mul_of_pos_right hc (octadicScale_pos r.level)
  have hNon := mul_le_mul_of_nonneg_left hWidth (show (0:ℝ) ≤ 19/80 by norm_num)
  have hD := coplanar_collar_dist h hy
  linarith only [hStrict,hNon,hD]

private theorem dropLast_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem planeEmbed_dist (x y : Ambient 2) :
    dist (planeEmbed x) (planeEmbed y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_three,Fin.sum_univ_two]
  have hs (v : Ambient 2) : (planeEmbed v).ofLp (2 : Fin 3) = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) v.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  have hc (v : Ambient 2) (j : Fin 2) : (planeEmbed v).ofLp j.castSucc = v.ofLp j := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) v.ofLp 0 j.castSucc = v.ofLp j
    exact Fin.snoc_castSucc _ _ _
  have h0 (v : Ambient 2) : (planeEmbed v).ofLp 0 = v.ofLp 0 := hc v 0
  have h1 (v : Ambient 2) : (planeEmbed v).ofLp 1 = v.ofLp 1 := hc v 1
  rw [h0 x,h1 x,h0 y,h1 y,hs x,hs y,dist_self]
  simp

/-- The full comparison ball around a physical marked-facet child center
projects strictly inside the parent's marked facet. -/
theorem marked_comparison_ball_projects_inside (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i)
    (hL : ∀ x y, |markedHeight h i x-markedHeight h i y| ≤ (Certificate.slope:ℝ)*dist x y)
    {z : Ambient 3}
    (hz : z ∈ ball (frameAt (markedHeight h i) (firstVertex i) (planeEmbed (squareCenter 0 q)))
      ((12/5:ℝ)*octadicScale q.level)) :
    dropLast z ∈ interior (markedCell i) := by
  let f := markedHeight h i
  let a := firstVertex i
  let e := planarChart f a
  let u := squareCenter 0 q
  let v := frameAt f a (planeEmbed u)
  have hq' : Maximal 0 (normalizedInterior h i) q := hq
  have hu : u ∈ closedSquare 0 q := openSquare_subset_closedSquare _ _ (squareCenter_mem_open _ _)
  by_contra hOut
  have hNot : e.symm (dropLast z) ∉ normalizedInterior h i := by
    change e (e.symm (dropLast z)) ∉ interior (markedCell i)
    rwa [e.apply_symm_apply]
  have hClear := hq'.1.2 u hu _ hNot
  have hProj := dropLast_dist_le v z
  have hv : dropLast v = e u := by rw [show v = frameAt f a (planeEmbed u) from rfl,frame_aligned,dropLast_graphLift]
  rw [hv] at hProj
  have hIso : dist (graphLift f (e u)) (graphLift f (dropLast z)) =
      dist u (e.symm (dropLast z)) := by
    nth_rw 1 [← e.apply_symm_apply (dropLast z)]
    change dist (graphLift f (planarChart f a u))
      (graphLift f (planarChart f a (e.symm (dropLast z)))) = _
    rw [← frame_aligned,← frame_aligned,(frameAt_isometry _ _).dist_eq,planeEmbed_dist]
  have hGraph := graphLift_dist_le f hL (e u) (dropLast z)
  rw [hIso] at hGraph
  have hR : dist v z < (12/5:ℝ)*octadicScale q.level := by simpa only [dist_comm] using (mem_ball.mp hz)
  have hS : Real.sqrt (1+(Certificate.slope:ℝ)^2) ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by positivity)]
    norm_num [Certificate.slope]
  have hBound := mul_le_mul_of_nonneg_right hS (dist_nonneg (x := e u) (y := dropLast z))
  have hBQ : (2:ℝ)*(12/5) < 10*Real.sqrt 3 := by
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow (10:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hQ := mul_lt_mul_of_pos_right hBQ (octadicScale_pos q.level)
  linarith only [hClear,hProj,hGraph,hR,hQ,hBound]

end ABG4.PhysicalGroupBallGeometry
