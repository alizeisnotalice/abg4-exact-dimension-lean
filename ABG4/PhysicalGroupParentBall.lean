module

public import ABG4.PhysicalGroupBallGeometry
public import Harmonic.AffineFaceFlux

@[expose] public section
namespace ABG4.PhysicalGroupParentBall
open Set Metric Harmonic PhysicalStage OctadicWhitney OrientedFacetWindows
  PhysicalMixedLayout RoundedGenerator SixFaces PhysicalGroupBallGeometry OrganizedSites
open scoped RealInnerProductSpace

/-- The same coplanar collar already clears the serial comparison ball
when a preceding site has equal width. -/
theorem coplanar_r42_collar_misses_serial_ball {origin : Ambient 2} {q r : Square}
    (h : Disjoint (openSquare origin q) (openSquare origin r))
    (hWidth : octadicScale q.level ≤ octadicScale r.level) {y : Ambient 2}
    (hy : ∀ i : Fin 2, |y.ofLp i-(squareCenter origin r).ofLp i| ≤
      ((Certificate.c:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ))*octadicScale r.level) :
    (37/50:ℝ)*octadicScale q.level < dist y (squareCenter origin q) := by
  have hc : (6/25:ℝ) < 1/2-((Certificate.c:ℝ)+3*(Certificate.b:ℝ)*(Certificate.tau:ℝ)) := by
    norm_num [Certificate.c,Certificate.a,Certificate.w,Certificate.b,Certificate.tau,
      Certificate.eps,Certificate.delta]
  have hStrict := mul_lt_mul_of_pos_right hc (octadicScale_pos r.level)
  have hNon := mul_le_mul_of_nonneg_left hWidth (show (0:ℝ) ≤ 6/25 by norm_num)
  have hD := coplanar_collar_dist h hy
  linarith only [hStrict,hNon,hD]

private theorem coord_dist_le (x y : Ambient 3) (i : Fin 3) : |x.ofLp i-y.ofLp i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

private theorem ball_subset_parent_of_walls {v : Ambient 3} {t : ℝ}
    (hWall : ∀ j : Fin 2, (72/5:ℝ)*t+5*|v.ofLp 2| ≤ 1/2-|v.ofLp j.castSucc|) :
    ball v ((12/5:ℝ)*t) ⊆ horizontalPyramid := by
  intro z hz j
  have hd := mem_ball.mp hz
  have hV (i : Fin 3) : |z.ofLp i| ≤ dist z v+|v.ofLp i| := by
    have h := abs_add_le (z.ofLp i-v.ofLp i) (v.ofLp i)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left (coord_dist_le z v i) _)
  have hVj := hV j.castSucc
  have hV2 := hV 2
  have hw := hWall j
  change |z.ofLp 2| < (1/5:ℝ)*(1/2-|z.ofLp j.castSucc|)
  linarith only [hd,hVj,hV2,hw]

private theorem dist_to_coordinate_wall (x : Ambient 2) (i : Fin 2) {a : ℝ} :
    ∃ y : Ambient 2, y.ofLp i = a ∧ dist x y = |x.ofLp i-a| := by
  let y : Ambient 2 := WithLp.toLp 2 (fun j => if j=i then a else x.ofLp j)
  have hi : y.ofLp i = a := ite_eq_left rfl
  have hj (j : Fin 2) (h : j ≠ i) : y.ofLp j = x.ofLp j := ite_eq_right h
  refine ⟨y,hi,?_⟩
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [PiLp.dist_sq_eq_of_L2,Fin.sum_univ_two]
  fin_cases i
  · change y.ofLp 0 = a at hi
    rw [hi,hj 1 (by decide),dist_self,Real.dist_eq]
    simp
  · change y.ofLp 1 = a at hi
    rw [hi,hj 0 (by decide),dist_self,Real.dist_eq]
    simp

private theorem parent_wall_margin {x : Ambient 2} {r : ℝ}
    (h : ∀ y ∉ flatInterior, r ≤ dist x y) (hx : x ∈ flatInterior) (j : Fin 2) :
    r ≤ 1/2-|x.ofLp j| := by
  let a : ℝ := if 0 ≤ x.ofLp j then 1/2 else -1/2
  obtain ⟨y,hy,hd⟩ := dist_to_coordinate_wall x j (a := a)
  have hxa := (flatInterior_iff x).mp hx j
  have hOut : y ∉ flatInterior := by
    intro hy'
    have he := (flatInterior_iff y).mp hy' j
    rw [hy] at he
    dsimp [a] at he
    split at he <;> linarith only [he.1,he.2]
  have h' := h y hOut
  rw [hd] at h'
  dsimp only [a] at h'
  split_ifs at h' with hp
  · have hh : x.ofLp j-1/2 ≤ 0 := by linarith only [hxa.2]
    rw [abs_of_nonpos hh] at h'
    rw [abs_of_nonneg hp]
    linarith only [h']
  · have hh : 0 ≤ x.ofLp j-(-1:ℝ)/2 := by linarith only [hxa.1]
    rw [abs_of_nonneg hh] at h'
    rw [abs_of_neg (lt_of_not_ge hp)]
    linarith only [h']

private theorem planeEmbed_height (x : Ambient 2) : (planeEmbed x).ofLp (2 : Fin 3) = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

private theorem planeEmbed_coord (x : Ambient 2) (i : Fin 2) :
    (planeEmbed x).ofLp i.castSucc = x.ofLp i := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 i.castSucc = x.ofLp i
  exact Fin.snoc_castSucc _ _ _

private theorem clearance_factor : (72/5:ℝ) ≤ 10*Real.sqrt 3 := by
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow (10:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

/-- A low parent's actual flat child has its complete comparison ball
inside the parent's pyramid. -/
theorem flat_comparison_ball_in_parent {q : Square} (hq : q ∈ flatCatalog) :
    ball (intrinsicPlacement flatVertex q).center ((12/5:ℝ)*octadicScale q.level) ⊆ horizontalPyramid := by
  let x := squareCenter flatVertex q
  have hu := openSquare_subset_closedSquare _ _ (squareCenter_mem_open flatVertex q)
  have hq' : Maximal flatVertex flatInterior q := hq
  apply ball_subset_parent_of_walls
  intro j
  change _ + 5*|(planeEmbed x).ofLp 2| ≤ 1/2-|(planeEmbed x).ofLp j.castSucc|
  rw [planeEmbed_height,planeEmbed_coord,abs_zero,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_right clearance_factor (octadicScale_pos _).le).trans
    (parent_wall_margin (hq'.1.2 x hu) (hq'.1.subset hu) j)

private theorem ringInterior_subset_flatInterior (i : Fin 4 × Bool) :
    interior (ringCell i) ⊆ flatInterior := by
  intro x hx
  obtain ⟨r,b⟩ := i
  obtain ⟨_,hp,hl,hu,_⟩ := ringInterior_strict hx
  apply (flatInterior_iff x).mpr
  intro j
  fin_cases r <;> fin_cases j <;> simp [ringP,ringQ,xCoord,yCoord] at hp hl hu ⊢ <;>
    constructor <;> linarith only [hp,hl,hu]

/-- A ring child uses Whitney clearance in its actual oriented facet to
fit the full comparison ball within the parent walls. -/
theorem ring_comparison_ball_in_parent (h : NodeIndex → ℝ) (i : Fin 4 × Bool) {q : Square}
    (hq : q ∈ catalog h (.inr i)) :
    ball (windowPlacement h (.inr i) q).center ((12/5:ℝ)*octadicScale q.level) ⊆ horizontalPyramid := by
  let a := firstVertex (.inr i)
  let e := planarChart (0 : Ambient 2 →ᵃ[ℝ] ℝ) a
  let u := squareCenter 0 q
  let x := e u
  have hu := openSquare_subset_closedSquare _ _ (squareCenter_mem_open 0 q)
  have hq' : Maximal 0 (normalizedInterior h (.inr i)) q := hq
  have hCenter : (windowPlacement h (.inr i) q).center = planeEmbed x := by
    change frameAt 0 a (planeEmbed u) = planeEmbed (planarChart 0 a u)
    rw [frame_aligned]
    rfl
  have hInside : x ∈ flatInterior := ringInterior_subset_flatInterior i (hq'.1.subset hu)
  have hClear (y : Ambient 2) (hy : y ∉ flatInterior) :
      10*Real.sqrt 3*octadicScale q.level ≤ dist x y := by
    have hOut : e.symm y ∉ normalizedInterior h (.inr i) := by
      intro hie
      change e (e.symm y) ∈ interior (ringCell i) at hie
      rw [e.apply_symm_apply] at hie
      exact hy (ringInterior_subset_flatInterior i hie)
    have hI := hq'.1.2 u hu _ hOut
    have hD : dist x y = dist u (e.symm y) := by
      rw [← isometry_planeEmbed.dist_eq x y]
      have hX : planeEmbed x = frameAt 0 a (planeEmbed u) := hCenter.symm
      have hY : planeEmbed y = frameAt 0 a (planeEmbed (e.symm y)) := by
        rw [frame_aligned]
        change planeEmbed y = planeEmbed (e (e.symm y))
        rw [e.apply_symm_apply]
      rw [hX,hY,(frameAt_isometry _ _).dist_eq,isometry_planeEmbed.dist_eq]
    exact hI.trans_eq hD.symm
  rw [hCenter]
  apply ball_subset_parent_of_walls
  intro j
  rw [planeEmbed_height,planeEmbed_coord,abs_zero,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_right clearance_factor (octadicScale_pos _).le).trans
    (parent_wall_margin hClear hInside j)

/-- The central child ball fits in the parent pyramid with the actual
rounded-profile depth and central triangle width bounds. -/
theorem central_comparison_ball_in_parent (h : NodeIndex → ℝ) (i : TriangleIndex) {q : Square}
    (hq : q ∈ catalog h (.inl i))
    (hL : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤ (Certificate.slope:ℝ)*dist x y)
    (hDepth : ∀ x ∈ triangleCell i, |markedHeight h (.inl i) x| ≤ 2*(Certificate.eps:ℝ)) :
    ball (windowPlacement h (.inl i) q).center ((12/5:ℝ)*octadicScale q.level) ⊆ horizontalPyramid := by
  let Q := windowPlacement h (.inl i) q
  have h0 : Q.center ∈ ball (frameAt (markedHeight h (.inl i)) (firstVertex (.inl i))
      (planeEmbed (squareCenter 0 q))) ((12/5:ℝ)*octadicScale q.level) :=
    mem_ball_self (by positivity [octadicScale_pos q.level])
  have hP := marked_comparison_ball_projects_inside h (.inl i) hq hL h0
  have hDepth' := hDepth (dropLast Q.center) (interior_subset hP)
  rw [windowPlacement_center h (.inl i) q] at hDepth'
  have ht := central_catalog_width_le h i hq hL
  have hNum : (72/5:ℝ)*(3*(Certificate.tau:ℝ))+5*(2*(Certificate.eps:ℝ)) <
      1/2-(Certificate.c:ℝ) := by
    norm_num [Certificate.tau,Certificate.eps,Certificate.delta,Certificate.c,Certificate.a,Certificate.w]
  apply ball_subset_parent_of_walls
  intro j
  have hBound := triangleInterior_inside_collar hP j
  change |Q.center.ofLp j.castSucc| < (Certificate.c:ℝ) at hBound
  change |Q.center.ofLp 2| ≤ 2*(Certificate.eps:ℝ) at hDepth'
  linarith only [ht,hBound,hDepth',hNum]

private theorem chart_dist_center (Q : OctadicPlacement) (x : Ambient 3) :
    dist (Q.chart x) Q.center = octadicScale Q.exponent*dist x 0 := by
  have hCenter : Q.place 0 = Q.center := by simp [OctadicPlacement.place]
  rw [← hCenter]
  exact Q.dist_place x 0

private theorem ball_parent_mem (Q : OctadicPlacement) {x : Ambient 3}
    (hx : x ∈ ball (0 : Ambient 3) (12/5)) :
    Q.chart x ∈ ball Q.center ((12/5:ℝ)*octadicScale Q.exponent) := by
  rw [mem_ball,chart_dist_center,mul_comm (12/5:ℝ)]
  exact mul_lt_mul_of_pos_left (mem_ball.mp hx) (octadicScale_pos _)

private theorem chart_height_test (P : CapProfile) (Q : OctadicPlacement)
    (I : LocalFacetGeometry P Q) {x : Ambient 3}
    (hP : Q.chart x ∈ horizontalPyramid)
    (hx : dropLast (Q.chart x) ∈ P.cell I.cell) :
    Q.chart x ∈ graphCap P ↔ x ∈ upperHalfSpace 2 := by
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  change Q.chart x ∈ horizontalPyramid ∧ P.height (dropLast (Q.chart x)) < (Q.chart x).ofLp 2 ↔
    0 < x.ofLp 2
  rw [and_iff_right hP,P.height_eq hx,← sub_pos]
  have hp : dropLast (Q.chart x) = dropLast Q.center + t • dropLast (Q.frame x) := by
    apply WithLp.ofLp_injective
    funext i
    rfl
  have ha := (P.affineHeight I.cell).map_vadd (dropLast Q.center)
    (t • dropLast (Q.frame x))
  change P.affineHeight I.cell (t • dropLast (Q.frame x) + dropLast Q.center) =
    (P.affineHeight I.cell).linear (t • dropLast (Q.frame x))+P.affineHeight I.cell (dropLast Q.center) at ha
  rw [map_smul,smul_eq_mul,I.center] at ha
  rw [hp,add_comm (dropLast Q.center),ha]
  change 0 < Q.center.ofLp 2+t*(Q.frame x).ofLp 2 -
    (t*(P.affineHeight I.cell).linear (dropLast (Q.frame x))+Q.center.ofLp 2) ↔ _
  rw [show Q.center.ofLp 2+t*(Q.frame x).ofLp 2 -
    (t*(P.affineHeight I.cell).linear (dropLast (Q.frame x))+Q.center.ofLp 2) =
      t*((Q.frame x).ofLp 2-(P.affineHeight I.cell).linear (dropLast (Q.frame x))) by ring,
    I.normal,mul_pos_iff_of_pos_left ht,mul_pos_iff_of_pos_left I.normalScale_pos]

private theorem marked_ball_in_parent (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i)
    (hL : ∀ k : TriangleIndex, ∀ x y, |markedHeight h (.inl k) x-markedHeight h (.inl k) y| ≤
      (Certificate.slope:ℝ)*dist x y)
    (hDepth : ∀ k : TriangleIndex, ∀ x ∈ triangleCell k,
      |markedHeight h (.inl k) x| ≤ 2*(Certificate.eps:ℝ)) :
    ball (windowPlacement h i q).center ((12/5:ℝ)*octadicScale q.level) ⊆ horizontalPyramid := by
  rcases i with i | i
  · exact central_comparison_ball_in_parent h i hq (hL i) (hDepth i)
  · exact ring_comparison_ball_in_parent h i hq

private theorem layout_parent_ball {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ)
    {w : Word (count (roundedNodeHeight tapered))} {a : Label (count (roundedNodeHeight tapered))}
    (ha : allowed (roundedNodeHeight tapered) p w a) :
    let Q := (mark (roundedNodeHeight tapered) a).placement (roundedNodeHeight tapered)
    Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ horizontalPyramid ∧
    ∀ x ∈ ball (0 : Ambient 3) (12/5),
      Q.chart x ∈ graphCap (profileAt p (positiveProfile B) w.length) ↔ x ∈ upperHalfSpace 2 := by
  let h := roundedNodeHeight tapered
  have hm := mark_admitted h a
  change (mark h a).high ↔ highLabel p w.length at ha
  dsimp only
  generalize he : mark h a = m at ha hm ⊢
  classical
  rcases m with q | ⟨i,q⟩
  · have hlo : ¬ highLabel p w.length := ha.mpr
    let Q := intrinsicPlacement flatVertex q
    have hBall : Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ horizontalPyramid := by
      rintro _ ⟨x,hx,rfl⟩
      exact flat_comparison_ball_in_parent hm (ball_parent_mem Q hx)
    change Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ horizontalPyramid ∧ _
    refine ⟨hBall,fun x hx => ?_⟩
    rw [show profileAt p (positiveProfile B) w.length = CapProfile.flat from by rw [profileAt,ite_eq_right hlo]]
    exact chart_height_test _ _ (flatLocalFacetGeometry hm) (hBall ⟨x,hx,rfl⟩) trivial
  · have hhi : highLabel p w.length := ha.mp trivial
    let Q := windowPlacement h i q
    let P := roundedProfile tapered B.nonpos B.support
    have hBall : Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ horizontalPyramid := by
      rintro _ ⟨x,hx,rfl⟩
      exact marked_ball_in_parent h i hm B.centralSlope
        (rounded_central_depth tapered B.depth B.nonpos) (ball_parent_mem Q hx)
    change Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ horizontalPyramid ∧ _
    refine ⟨hBall,fun x hx => ?_⟩
    rw [show profileAt p (positiveProfile B) w.length = P from by
      rw [profileAt,ite_eq_left hhi]; rfl]
    have hPr := marked_comparison_ball_projects_inside h i hm
      (marked_slope_of_central h B.centralSlope i) (ball_parent_mem Q hx)
    let I := roundedLocalFacetGeometry tapered i hm B.centralSlope B.depth B.nonpos B.support
    have hCell : P.cell I.cell = markedCell i := nodalProfile_cell _ _ _ _
    exact chart_height_test P Q I (hBall ⟨x,hx,rfl⟩) (hCell ▸ interior_subset hPr)

/-- At the installation immediately following its actual parent, the
candidate site's full comparison ball is in the parent window and is
exactly an affine half ball in the candidate's oriented coordinates. -/
theorem actual_parent_stage_comparison_ball {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {n : ℕ} (hn : 0 < n) :
    let T := tree tapered p
    let Q := (T.site n).placement
    Q.chart '' ball (0 : Ambient 3) (12/5) ⊆ siteWindow (T.site (T.parent n)) ∧
    Q.chart ⁻¹' fluidStage p (positiveProfile B) T.site (T.parent n+1) ∩
      ball (0 : Ambient 3) (12/5) = upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) := by
  dsimp only
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let T := tree tapered p
  let w := R.enumeration n
  let par := R.parent w
  obtain ⟨a,ha,he⟩ := R.exists_parent_child w (R.enumeration_ne_root hn)
  have hl : T.localPlacement n = (mark h a).placement h := by
    change L.localAt w = _
    rw [he,L.localAt_extend par ha]
    rfl
  have hp : (T.site (T.parent n)).generation = (par.val).length := (L.site_metrics par).2
  obtain ⟨hB,hFlat⟩ := layout_parent_ball B p (show allowed h p par.val a from ha)
  let s := T.site (T.parent n)
  let Q := (mark h a).placement h
  have hc : (T.site n).placement = s.placement.child Q := by
    rw [T.site_step hn]
    change s.placement.child (T.localPlacement n) = s.placement.child Q
    rw [hl]
  have hWin : (T.site n).placement.chart '' ball (0 : Ambient 3) (12/5) ⊆ siteWindow s := by
    rw [hc,OctadicPlacement.child_chart_image]
    exact image_mono hB
  refine ⟨hWin,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hBall⟩
    have hw := hWin ⟨x,hBall,rfl⟩
    have hEq := fluidStage_succ_inter_window p (positiveProfile B) T.site (T.parent n)
      (actual_stage_flat B p (T.parent n))
    have hMem : (T.site n).placement.chart x ∈ siteCap p (positiveProfile B) s := hEq ▸ ⟨hx,hw⟩
    have hChange : (T.site n).placement.chart x = s.placement.chart (Q.chart x) := by
      rw [hc]
      exact s.placement.child_place Q x
    rw [hChange] at hMem
    have hLocal : Q.chart x ∈ graphCap (profileAt p (positiveProfile B) s.generation) := by
      obtain ⟨v,hv,heq⟩ := hMem
      rwa [← s.placement.chart.injective heq]
    rw [hp] at hLocal
    exact ⟨(hFlat x hBall).mp hLocal,hBall⟩
  · rintro ⟨hx,hBall⟩
    have hLocal := (hFlat x hBall).mpr hx
    have hChange : (T.site n).placement.chart x = s.placement.chart (Q.chart x) := by
      rw [hc]
      exact s.placement.child_place Q x
    have hMem : (T.site n).placement.chart x ∈ siteCap p (positiveProfile B) s := by
      rw [hChange]
      refine ⟨Q.chart x,?_,rfl⟩
      rwa [hp]
    have hEq := fluidStage_succ_inter_window p (positiveProfile B) T.site (T.parent n)
      (actual_stage_flat B p (T.parent n))
    exact ⟨(show (T.site n).placement.chart x ∈ _ ∩ siteWindow s from hEq.symm ▸ hMem).1,hBall⟩

end ABG4.PhysicalGroupParentBall
