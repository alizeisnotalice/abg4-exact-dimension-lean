module

public import ABG4.PhysicalAge
public import ABG4.OrganizedSites
public import Harmonic.PlanarLayers

@[expose] public section
namespace ABG4.WidthAgeGeometry
open Set Metric Filter MeasureTheory Harmonic PhysicalStage PhysicalAge
  OrganizedSites OctadicWhitney RoundedGenerator OrientedFacetWindows SixFaces
open scoped ENNReal

variable {count : ℕ → ℕ} {R : Rules count}

/-- The pre-group stage contains exactly the windows installed at strictly
larger widths. Empty width levels use the same cutoff as their neighbours. -/
noncomputable def widthStart (L : Layout R) (k : ℕ) : ℕ := by
  classical
  exact if k = 0 then 0 else Nat.find (L.exists_physical_cutoff (k-1))

theorem lt_widthStart_iff (L : Layout R) (k n : ℕ) :
    n < widthStart L k ↔ (L.numbered.site n).placement.exponent < k := by
  classical
  by_cases hk : k = 0
  · simp [widthStart, hk]
  · simp only [widthStart, hk, ↓reduceIte]
    exact (Nat.find_spec (L.exists_physical_cutoff (k-1)) n).trans (by omega)

theorem widthStart_monotone (L : Layout R) : Monotone (widthStart L) := by
  intro k₁ k₂ hk
  by_contra! h
  have h₁ := (lt_widthStart_iff L k₁ (widthStart L k₂)).mp h
  exact (Nat.lt_irrefl _)
    ((lt_widthStart_iff L k₂ (widthStart L k₂)).mpr (h₁.trans_le hk))

/-- The finite block of the actual ordered layout installed at width (8^{-k}). -/
noncomputable def widthSites (L : Layout R) (k : ℕ) : Finset ℕ :=
  Finset.Ico (widthStart L k) (widthStart L (k+1))

theorem mem_widthSites_iff (L : Layout R) (k n : ℕ) :
    n ∈ widthSites L k ↔ (L.numbered.site n).placement.exponent = k := by
  rw [widthSites, Finset.mem_Ico, ← not_lt, lt_widthStart_iff, lt_widthStart_iff]
  omega

/-- Distinct sites at one physical width have incomparable addresses and
therefore disjoint windows, irrespective of chart orientations. -/
theorem widthSites_windows_disjoint (L : Layout R) {p : ℝ} {profile : CapProfile}
    (G : L.Geometry p profile) {k n m : ℕ} (hn : n ∈ widthSites L k)
    (hm : m ∈ widthSites L k) (hne : n ≠ m) :
    Disjoint (siteWindow (L.numbered.site n)) (siteWindow (L.numbered.site m)) := by
  let u := R.enumeration n
  let v := R.enumeration m
  have hu := (L.site_metrics u).1
  have hv := (L.site_metrics v).1
  have he : level u.val = level v.val := by
    rw [← hu, ← hv]
    simpa only [u, v, R.index_enumeration] using
      ((mem_widthSites_iff L k n).mp hn).trans ((mem_widthSites_iff L k m).mp hm).symm
  have hne' : u.val ≠ v.val := by
    intro h
    exact hne (R.enumeration.injective (Subtype.ext h))
  have h1 : ¬ u.val <+: v.val := fun h => (ne_of_lt (level_lt_of_proper_prefix h hne')) he
  have h2 : ¬ v.val <+: u.val := fun h => (ne_of_lt (level_lt_of_proper_prefix h hne'.symm)) he.symm
  have h := G.windows.incomparable_disjoint h1 h2
  change Disjoint (L.window u) (L.window v) at h
  simpa only [Layout.window, u, v, R.index_enumeration] using h

noncomputable def preWidth (p : ℝ) (profile : CapProfile) (L : Layout R) (k : ℕ) :
    Set (Ambient 3) :=
  fluidStage p profile L.numbered.site (widthStart L k)

theorem preWidth_union (p : ℝ) (profile : CapProfile) (L : Layout R) :
    (⋃ k, preWidth p profile L k) = horizontalRoot (graft p profile L.numbered.site) := by
  rw [← fluidStage_union]
  refine Subset.antisymm (iUnion_subset fun k => subset_iUnion _ (widthStart L k)) ?_
  refine iUnion_subset fun n => ?_
  let k := (L.numbered.site n).placement.exponent+1
  have hn : n < widthStart L k := (lt_widthStart_iff L k n).mpr (Nat.lt_succ_self _)
  exact (fluidStage_monotone p profile L.numbered.site hn.le).trans
    (subset_iUnion (preWidth p profile L) k)

theorem preWidth_monotone (p : ℝ) (profile : CapProfile) (L : Layout R) :
    Monotone (preWidth p profile L) :=
  (fluidStage_monotone p profile L.numbered.site).comp (widthStart_monotone L)

theorem preWidth_subset_terminal (p : ℝ) (profile : CapProfile) (L : Layout R) (k : ℕ) :
    preWidth p profile L k ⊆ horizontalRoot (graft p profile L.numbered.site) := by
  rw [← preWidth_union p profile L]
  exact subset_iUnion _ k

theorem preWidth_upper (p : ℝ) (profile : CapProfile) (L : Layout R) (k : ℕ) :
    upperHalfSpace 2 ⊆ preWidth p profile L k := subset_union_left

theorem preWidth_open (p : ℝ) (profile : CapProfile) (L : Layout R) (k : ℕ) :
    IsOpen (preWidth p profile L k) := fluidStage_open _ _ _ _

theorem preWidth_exit_convergence (p : ℝ) (profile : CapProfile) (L : Layout R)
    (hInside : ∀ n, siteWindow (L.numbered.site n) ⊆ horizontalPyramid) :
    ∀ᵐ w ∂rootExperiment, Tendsto (fun k => rootObservation (preWidth p profile L k) w) atTop
      (nhds (rootObservation (horizontalRoot (graft p profile L.numbered.site)) w)) := by
  have hBelow : ∀ x ∈ (⋃ k, preWidth p profile L k), -(1/10:ℝ) ≤ x.ofLp 2 := by
    rw [preWidth_union]
    exact horizontalRoot_bounded_below (graft_subset_horizontalPyramid p profile _ hInside)
  simpa only [preWidth_union] using
    rootExperiment_stage_convergence _ (preWidth_open p profile L)
      (preWidth_monotone p profile L) hBelow

/-- The layout's next child, when its local placement uses a marked Whitney
square, is in the geometric late-child union precisely at the expected lag. -/
theorem layout_child_window_subset_late {L : Layout R} (w : R.Address) {a : Label count}
    (ha : R.allowed w.val a) (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i) (hChart : L.childChart w.val a = windowPlacement h i q)
    {j : ℕ} (hDepth :
      (L.numbered.site (R.index w)).placement.exponent+j <
        (L.numbered.site (R.index (R.extend w ha))).placement.exponent) :
    L.window (R.extend w ha) ⊆ lateChildWindows h (L.numbered.site (R.index w)).placement j := by
  rw [L.window_extend w ha, hChart, ← window_eq_placement_image]
  have hEq : (L.numbered.site (R.index (R.extend w ha))).placement.exponent =
      (L.numbered.site (R.index w)).placement.exponent+q.level := by
    rw [L.numbered_site_extend w ha, hChart]
    rfl
  rw [hEq] at hDepth
  exact fun _ hx => ⟨i,q,hq, Nat.add_lt_add_iff_left.mp hDepth,hx⟩

theorem preWidth_at_site_subset_post (p : ℝ) (profile : CapProfile) (L : Layout R)
    (n : ℕ) :
    preWidth p profile L (L.numbered.site n).placement.exponent ⊆
      fluidStage p profile L.numbered.site (n+1) := by
  apply fluidStage_monotone
  have hn : ¬ n < widthStart L (L.numbered.site n).placement.exponent := by
    rw [lt_widthStart_iff]
    exact Nat.lt_irrefl _
  omega

/-- The physical scaled coordinates of an actual hit, in its old site chart. -/
noncomputable def projectedHit (D : Set (Ambient 3)) (Q : OctadicPlacement)
    (w : Ambient 2 × Path (Ambient 3)) : Ambient 2 :=
  dropLast (Q.chart.symm (rootObservation D w))

theorem measurable_projectedHit {D : Set (Ambient 3)} (hD : IsOpen D)
    (Q : OctadicPlacement) : Measurable (projectedHit D Q) :=
  (continuous_dropLast 2).measurable.comp
    (Q.chart.symm.continuous.measurable.comp (measurable_rootObservation hD))

private theorem chart_dist_of_success {D pre stage : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ stage) (hStage : stage ⊆ D)
    (Q : OctadicPlacement) {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent)) :
    dist (Q.chart.symm (rootObservation stage w)) (Q.chart.symm (rootObservation pre w)) ≤
      (Certificate.eta : ℝ) := by
  have hClose := stage_observations_close hD hPre hStage hfin hgood
  have hScale := Q.dist_place (Q.chart.symm (rootObservation stage w))
      (Q.chart.symm (rootObservation pre w))
  change dist (Q.chart (Q.chart.symm (rootObservation stage w)))
      (Q.chart (Q.chart.symm (rootObservation pre w))) = _ at hScale
  simp only [Q.chart.apply_symm_apply] at hScale
  rw [hScale, mul_comm (Certificate.eta : ℝ)] at hClose
  exact (mul_le_mul_iff_right₀ (octadicScale_pos _)).mp hClose

private theorem projection_dist_le (x y : Ambient 3) :
    dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 x y, Fin.sum_univ_two, Fin.sum_univ_three]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem projectedHit_dist_of_success {D pre stage : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ stage) (hStage : stage ⊆ D)
    (Q : OctadicPlacement) {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent)) :
    dist (projectedHit stage Q w) (projectedHit pre Q w) ≤ (Certificate.eta : ℝ) :=
  (projection_dist_le _ _).trans (chart_dist_of_success hD hPre hStage Q hfin hgood)

def square (s : ℝ) : Set (Ambient 2) := {x | ∀ i : Fin 2, |x.ofLp i| ≤ s}

theorem mem_square_of_dist_le {a b : Ambient 2} {s r : ℝ}
    (ha : a ∈ square s) (hab : dist a b ≤ r) : b ∈ square (s+r) := by
  intro i
  have h := PiLp.dist_apply_le a b i
  rw [Real.dist_eq, abs_sub_comm] at h
  have ht := abs_add_le (b.ofLp i-a.ofLp i) (a.ofLp i)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add (h.trans hab) (ha i)) |>.trans_eq (add_comm _ _)

/-- The coarse success event routes a terminal cylinder hit to the padded
square in the corresponding width-group chart. -/
theorem projected_pre_mem_padded_square {D pre : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (hTerminal : rootObservation D w ∈ Q.chart '' horizontalPyramid) :
    projectedHit pre Q w ∈ square (1/2+(Certificate.eta : ℝ)) := by
  apply mem_square_of_dist_le (a := projectedHit D Q w) _
    (projectedHit_dist_of_success hD hPre Subset.rfl Q hfin hgood)
  obtain ⟨z, hz, he⟩ := hTerminal
  intro i
  have hWall := hz i
  have hCoord : (projectedHit D Q w).ofLp i = z.ofLp i.castSucc := by
    simp only [projectedHit, ← he, Homeomorph.symm_apply_apply]
    rfl
  rw [hCoord]
  linarith only [hWall, abs_nonneg (z.ofLp 2)]

/-- For a central next child the corresponding flat projection lies in the
central padded square, with the real rounded R42 facet in the hypothesis. -/
theorem projected_pre_mem_central_square {D pre : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (h : NodeIndex → ℝ) (i : TriangleIndex) {q : Square}
    (hq : q ∈ catalog h (.inl i))
    (hSlope : ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤
      (Certificate.slope:ℝ)*dist x y)
    (hTerminal : rootObservation D w ∈ Q.chart '' window h (.inl i) q) :
    projectedHit pre Q w ∈ square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) := by
  apply mem_square_of_dist_le (a := projectedHit D Q w) _
    (projectedHit_dist_of_success hD hPre Subset.rfl Q hfin hgood)
  obtain ⟨z, hz, he⟩ := hTerminal
  have hI := window_projects_inside h (.inl i) hq hSlope hz
  intro j
  simpa only [projectedHit, ← he, Homeomorph.symm_apply_apply] using
    (triangleInterior_inside_collar hI j).le

/-- The same path comparison yields the two R42 deep-core thresholds. -/
theorem projected_pre_outside_deep_square {D pre : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (hTerminal : projectedHit D Q w ∉ square ((Certificate.a : ℝ)-4*(Certificate.eta : ℝ))) :
    projectedHit pre Q w ∉ square ((Certificate.a : ℝ)-5*(Certificate.eta : ℝ)) := by
  intro h
  apply hTerminal
  have hd := projectedHit_dist_of_success hD hPre Subset.rfl Q hfin hgood
  rw [dist_comm] at hd
  convert mem_square_of_dist_le h hd using 2
  ring

theorem projected_post_mem_deep_square {D pre post : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ post) (hPost : post ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (hTerminal : projectedHit D Q w ∈ square ((Certificate.a : ℝ)-4*(Certificate.eta : ℝ))) :
    projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ)) := by
  have hDPre := projectedHit_dist_of_success hD (hPre.trans hPost) Subset.rfl Q hfin hgood
  have hPostPre := projectedHit_dist_of_success hD hPre hPost Q hfin hgood
  have hPostPre' : dist (projectedHit pre Q w) (projectedHit post Q w) ≤
      (Certificate.eta : ℝ) := by rwa [dist_comm]
  have hDP := (dist_triangle (projectedHit D Q w) (projectedHit pre Q w)
      (projectedHit post Q w)).trans (add_le_add hDPre hPostPre')
  convert mem_square_of_dist_le hTerminal hDP using 2
  ring

private theorem plane_mem_outward_closure {D : Set (Ambient 3)}
    (hSub : upperHalfSpace 2 ⊆ D) (x : Ambient 2) : planeEmbed x ∈ closure D := by
  have hCont : Continuous (fun v : ℝ => horizontalLayer v x) :=
    continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
  have hZero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hIncl : (fun v : ℝ => horizontalLayer v x) '' Ioi 0 ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    apply hSub
    change 0 < (horizontalLayer v x).ofLp (Fin.last 2)
    simpa only [horizontalLayer_height] using (mem_Ioi.mp hv)
  exact closure_mono hIncl
    (image_closure_subset_closure_image hCont ⟨0, hZero, horizontalLayer_zero x⟩)

/-- A planar entrance can already lie on the stage boundary. This case
also yields a boundary observation with the time-zero convention. -/
theorem rootObservation_frontier {D : Set (Ambient 3)} (hD : IsOpen D)
    (hSub : upperHalfSpace 2 ⊆ D) {w : Ambient 2 × Path (Ambient 3)}
    (hZero : w.2 0 = 0)
    (hfinite : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤) :
    rootObservation D w ∈ frontier D := by
  let path := translatePath (planeEmbed w.1) w.2
  have hStart : path 0 = planeEmbed w.1 := by simp [path, hZero]
  by_cases hIn : path 0 ∈ D
  · exact exitPoint_mem_frontier hD hIn hfinite
  · have hT : exitTime D path = 0 := by
      apply le_antisymm _ bot_le
      simpa using (exitTime_le_iff_exists hD path 0).2 ⟨0, le_rfl, hIn⟩
    change path (exitTime D path).toNNReal ∈ frontier D
    rw [hT, ENNReal.toNNReal_zero, hStart, frontier, hD.interior_eq]
    exact ⟨plane_mem_outward_closure hSub w.1, fun h => hIn (hStart ▸ h)⟩

private theorem norm_lt_one_of_pyramid {x : Ambient 3} (hx : x ∈ horizontalPyramid) :
    ‖x‖ < 1 := by
  have hWall₀ := hx 0
  have hWall₁ := hx 1
  change |x.ofLp 2| < (1/5)*(1/2-|x.ofLp 0|) at hWall₀
  change |x.ofLp 2| < (1/5)*(1/2-|x.ofLp 1|) at hWall₁
  have h₀ : |x.ofLp 0| ≤ 1/2 := by linarith only [hWall₀, abs_nonneg (x.ofLp 2)]
  have h₁ : |x.ofLp 1| ≤ 1/2 := by linarith only [hWall₁, abs_nonneg (x.ofLp 2)]
  have h₂ : |x.ofLp 2| ≤ 1/10 := by linarith only [hWall₀, abs_nonneg (x.ofLp 0)]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h₀' := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  simp only [sq_abs] at h₀' h₁' h₂'
  linarith only [h₀', h₁', h₂']

theorem siteWindow_subset_center_ball (s : Site) :
    siteWindow s ⊆ ball s.placement.center (octadicScale s.placement.exponent) := by
  rintro _ ⟨x,hx,rfl⟩
  have hZero : s.placement.place 0 = s.placement.center := by simp [OctadicPlacement.place]
  rw [mem_ball, ← hZero]
  change dist (s.placement.place x) (s.placement.place 0) < _
  rw [OctadicPlacement.dist_place, dist_zero_right]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (norm_lt_one_of_pyramid hx) (octadicScale_pos _)

/-- At a width-group start a successful path ending in the site cylinder
hits the old plane in the radius-(12/5) chart. The local half-ball identity
is the spatial input. This lemma includes the stage-boundary time-zero case. -/
theorem pre_observation_on_old_plane {D pre : Set (Ambient 3)}
    (hD : IsOpen D) (hPreO : IsOpen pre) (hPre : pre ⊆ D)
    (hUpper : upperHalfSpace 2 ⊆ pre) (Q : OctadicPlacement)
    (hChart : Q.chart ⁻¹' pre ∩ ball (0 : Ambient 3) (12/5) =
      upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5))
    {w : Ambient 2 × Path (Ambient 3)} (hZero : w.2 0 = 0)
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (hTerminal : rootObservation D w ∈ Q.chart '' horizontalPyramid) :
    (Q.chart.symm (rootObservation pre w)).ofLp 2 = 0 := by
  let x := Q.chart.symm (rootObservation pre w)
  have hInBall : x ∈ ball (0 : Ambient 3) (12/5) := by
    obtain ⟨z, hz, he⟩ := hTerminal
    have hd := chart_dist_of_success hD hPre Subset.rfl Q hfin hgood
    rw [← he, Homeomorph.symm_apply_apply] at hd
    change dist z x ≤ _ at hd
    rw [mem_ball]
    have hDist := dist_triangle x z (0 : Ambient 3)
    rw [dist_comm x z, dist_zero_right z] at hDist
    have hNorm := norm_lt_one_of_pyramid hz
    have hEta : (Certificate.eta : ℝ) < 1 := by norm_num [Certificate.eta]
    linarith only [hDist, hd, hNorm, hEta]
  have hPreFin : exitTime pre (translatePath (planeEmbed w.1) w.2) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (exitTime_mono_domain hPre _)
  have hFront := rootObservation_frontier hPreO hUpper hZero hPreFin
  change rootObservation pre w ∈ closure pre \ interior pre at hFront
  have hCl : x ∈ closure (Q.chart ⁻¹' pre) := by
    rw [← Q.chart.preimage_closure]
    change Q.chart x ∈ closure pre
    simpa only [x, Homeomorph.apply_symm_apply] using hFront.1
  have hx' : x ∈ closure (ball (0 : Ambient 3) (12/5) ∩ Q.chart ⁻¹' pre) :=
    isOpen_ball.inter_closure ⟨hInBall, hCl⟩
  have hLower : 0 ≤ x.ofLp 2 := by
    have hClSub : closure (ball (0 : Ambient 3) (12/5) ∩ Q.chart ⁻¹' pre) ⊆
        {y | 0 ≤ y.ofLp (2:Fin 3)} := by
      apply closure_minimal _ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2))
      rw [inter_comm, hChart]
      exact fun y hy => (show 0 < y.ofLp 2 from hy.1).le
    exact hClSub hx'
  have hUpper' : x.ofLp 2 ≤ 0 := by
    apply le_of_not_gt
    intro hx
    have hb : x ∈ upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) := ⟨hx, hInBall⟩
    rw [← hChart] at hb
    apply hFront.2
    rw [hPreO.interior_eq]
    have hIn : Q.chart x ∈ pre := hb.1
    simpa only [x, Homeomorph.apply_symm_apply] using hIn
  exact le_antisymm hUpper' hLower

private theorem flat_frameLinear (v : Ambient 3) :
    frameLinear (0 : Ambient 2 →ᵃ[ℝ] ℝ) v = v := by
  have sx : slopeX (0 : Ambient 2 →ᵃ[ℝ] ℝ) = 0 :=
    LinearMap.zero_apply (point 1 0)
  have sy : slopeY (0 : Ambient 2 →ᵃ[ℝ] ℝ) = 0 :=
    LinearMap.zero_apply (point 0 1)
  apply WithLp.ofLp_injective
  funext j
  rw [frameLinear_apply]
  fin_cases j <;>
    norm_num [inwardNormal, firstTangent, secondTangent, normalVector, firstVector,
      secondVector, normalNorm, tangentNorm, normalSquare, tangentSquare, sx, sy, vec] <;> rfl

private theorem flat_frameAt_projection (a : Ambient 2) (v : Ambient 3) :
    dropLast (frameAt 0 a v) = planarChart 0 a (dropLast v) := by
  rw [← dropLast_graphLift (0 : Ambient 2 →ᵃ[ℝ] ℝ) (planarChart 0 a (dropLast v)),
    ← frame_aligned]
  simp only [frameAt, frameEquiv_apply, flat_frameLinear]
  apply WithLp.ofLp_injective
  funext j
  change (graphLift 0 a).ofLp j.castSucc+v.ofLp j.castSucc =
    (graphLift 0 a).ofLp j.castSucc+(planeEmbed (dropLast v)).ofLp j.castSucc
  congr 1
  change v.ofLp j.castSucc = Fin.snoc (α := fun _ : Fin 3 => ℝ)
    (dropLast v).ofLp 0 j.castSucc
  rw [Fin.snoc_castSucc]
  rfl

/-- Flat-ring descendants project into the square of their actual Whitney
catalog. Consequently the sharper factor 19 applies to their projection. -/
theorem ring_window_projection_near_edge (h : NodeIndex → ℝ) (i : Fin 4 × Bool)
    {q : Square} (hq : q ∈ catalog h (.inr i)) {j : ℕ} (hj : 1 ≤ j) (hLag : j < q.level)
    {z : Ambient 3} (hz : z ∈ window h (.inr i) q) :
    dropLast z ∈ interior (ringCell i) ∧
      ∃ y ∈ frontier (ringCell i), dist (dropLast z) y < 19*octadicScale j := by
  refine ⟨window_projects_inside h (.inr i) hq (ring_slope h i) hz, ?_⟩
  obtain ⟨v, hv, rfl⟩ := hz
  let a := firstVertex (.inr i)
  let e := planarChart (0 : Ambient 2 →ᵃ[ℝ] ℝ) a
  have hs := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hv)
  obtain ⟨y, hy, hd⟩ := late_square_near_facet_edge hq hj hLag hs
  have hy' : e y ∈ frontier (ringCell i) := by
    apply frontier_interior_subset
    change y ∈ e ⁻¹' frontier (interior (ringCell i))
    rw [e.preimage_frontier]
    exact hy
  refine ⟨e y, hy', ?_⟩
  change dist (dropLast (frameAt 0 a v)) (e y) < _
  rw [flat_frameAt_projection]
  have hProj := projection_dist_le (frameAt 0 a (planeEmbed (dropLast v)))
    (frameAt 0 a (planeEmbed y))
  have hDist : dist (planeEmbed (dropLast v)) (planeEmbed y) = dist (dropLast v) y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 (dropLast v), Fin.sum_univ_three,
      Fin.sum_univ_two]
    change dist ((Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast v).ofLp 0) 0)
      ((Fin.snoc (α := fun _ : Fin 3 => ℝ) y.ofLp 0) 0)^2 +
      dist ((Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast v).ofLp 0) 1)
      ((Fin.snoc (α := fun _ : Fin 3 => ℝ) y.ofLp 0) 1)^2 +
      dist ((Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast v).ofLp 0) 2)
      ((Fin.snoc (α := fun _ : Fin 3 => ℝ) y.ofLp 0) 2)^2 = _
    rw [show (1:Fin 3) = (1:Fin 2).castSucc from rfl, show (2:Fin 3) = Fin.last 2 from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, dist_self]
    norm_num
  rw [(frameAt_isometry _ _).dist_eq, hDist, frame_aligned, frame_aligned,
    dropLast_graphLift, dropLast_graphLift] at hProj
  exact hProj.trans_lt hd

/-- The union of inner bands on the eight specific marked triangles. -/
noncomputable def ringInnerBand (r : ℝ) : Set (Ambient 2) :=
  ⋃ i : Fin 4 × Bool, ringCell i ∩ ⋃ y : frontier (ringCell i), ball (y : Ambient 2) r

/-- The same marked-triangle edge tubes, restricted to the outside of each
triangle. The tube width in the exterior case uses only the path motion. -/
noncomputable def ringOuterBand (r : ℝ) : Set (Ambient 2) :=
  ⋃ i : Fin 4 × Bool, (ringCell i)ᶜ ∩ {x | infDist x (frontier (ringCell i)) ≤ r}

theorem measurableSet_ringInnerBand (r : ℝ) : MeasurableSet (ringInnerBand r) :=
  MeasurableSet.iUnion fun i => (ringCell_closed i).measurableSet.inter
    (isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem measurableSet_ringOuterBand (r : ℝ) : MeasurableSet (ringOuterBand r) :=
  MeasurableSet.iUnion fun i => (ringCell_closed i).measurableSet.compl.inter
    (isClosed_le (continuous_infDist_pt (frontier (ringCell i))) continuous_const).measurableSet

/-- A nearby point outside the terminal child's marked triangle is within
the travel distance of its frontier, by crossing along the planar segment. -/
private theorem ring_frontier_from_crossing {i : Fin 4 × Bool} {x z : Ambient 2}
    (hx : x ∉ ringCell i) (hz : z ∈ ringCell i) :
    ∃ y ∈ frontier (ringCell i), dist x y ≤ dist x z := by
  have hProper : (ringCell i)ᶜ ≠ univ := by
    intro h
    exact (show z ∉ (ringCell i)ᶜ from not_not_intro hz) (h ▸ mem_univ z)
  obtain ⟨y, hy, he⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (show x ∈ (ringCell i)ᶜ from hx) hProper
  rw [frontier_compl] at hy
  have h : infDist x ((ringCell i)ᶜ)ᶜ ≤ dist x z :=
    infDist_le_dist_of_mem (by simpa only [compl_compl] using hz)
  rw [he] at h
  exact ⟨y, hy, h⟩

/-- A successful pre-group hit with a late ring child lies in an inner
Whitney band or in an exterior band with only the coarse travel radius. -/
theorem projected_pre_mem_ring_band {D pre : Set (Ambient 3)}
    (hD : IsOpen D) (hPre : pre ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (h : NodeIndex → ℝ) (i : Fin 4 × Bool) {q : Square}
    (hq : q ∈ catalog h (.inr i)) {j : ℕ} (hj : 1 ≤ j) (hLag : j < q.level)
    (hTerminal : rootObservation D w ∈ Q.chart '' window h (.inr i) q) :
    projectedHit pre Q w ∈ ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∨
    projectedHit pre Q w ∈ ringOuterBand (Certificate.eta : ℝ) := by
  have hClose := projectedHit_dist_of_success hD hPre Subset.rfl Q hfin hgood
  rw [dist_comm] at hClose
  obtain ⟨z, hz, he⟩ := hTerminal
  obtain ⟨hI, y, hy, hd⟩ := ring_window_projection_near_edge h i hq hj hLag hz
  have hProj : projectedHit D Q w = dropLast z := by
    rw [projectedHit, ← he, Homeomorph.symm_apply_apply]
  rw [hProj] at hClose
  by_cases hx : projectedHit pre Q w ∈ ringCell i
  · left
    exact mem_iUnion.mpr ⟨i, hx, mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr
      ((dist_triangle _ (dropLast z) _).trans_lt (by linarith only [hClose, hd]))⟩⟩
  · right
    obtain ⟨a, ha, h⟩ := ring_frontier_from_crossing hx (interior_subset hI)
    exact mem_iUnion.mpr ⟨i, hx, (infDist_le_dist_of_mem ha).trans (h.trans hClose)⟩

/-- Pathwise routing for the coarse and fine ages. A successful terminal
lag supplies its concrete next catalog square, which selects ring, central
collar, early core, or deep post-site observation. -/
theorem coarse_lag_position_split {D pre post : Set (Ambient 3)} (hD : IsOpen D)
    (hPre : pre ⊆ post) (hPost : post ⊆ D) (Q : OctadicPlacement)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    (hgood : rootStageContinuation pre w ∉
      coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent))
    (h : NodeIndex → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hSlope : ∀ i : TriangleIndex, ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤
      (Certificate.slope:ℝ)*dist x y)
    (hLag : rootObservation D w ∈ lateChildWindows h Q j) :
    projectedHit pre Q w ∈ ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∨
    projectedHit pre Q w ∈ ringOuterBand (Certificate.eta : ℝ) ∨
    (j < 56 ∧ projectedHit pre Q w ∈ square (Certificate.d : ℝ)) ∨
    (j < 56 ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square (Certificate.d : ℝ)) ∨
    (56 ≤ j ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square ((Certificate.a : ℝ)-5*(Certificate.eta : ℝ))) ∨
    (56 ≤ j ∧ projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ))) := by
  obtain ⟨i,q,hq,hlag,hWin⟩ := hLag
  rcases i with i | i
  · have hCentral := projected_pre_mem_central_square hD (hPre.trans hPost) Q
      hfin hgood h i hq (hSlope i) hWin
    right
    right
    by_cases hj' : j < 56
    · by_cases hCore : projectedHit pre Q w ∈ square (Certificate.d : ℝ)
      · exact Or.inl ⟨hj',hCore⟩
      · exact Or.inr (Or.inl ⟨hj',hCentral,hCore⟩)
    · right
      right
      by_cases hCore : projectedHit D Q w ∈ square ((Certificate.a : ℝ)-4*(Certificate.eta : ℝ))
      · exact Or.inr ⟨by omega, projected_post_mem_deep_square hD hPre hPost Q hfin hgood hCore⟩
      · exact Or.inl ⟨by omega, hCentral,
          projected_pre_outside_deep_square hD (hPre.trans hPost) Q hfin hgood hCore⟩
  · rcases projected_pre_mem_ring_band hD (hPre.trans hPost) Q hfin hgood h i hq
      (by omega) hlag hWin with hInner | hOuter
    · exact Or.inl hInner
    · exact Or.inr (Or.inl hOuter)

/-- In the installed layout the coarse-to-post comparison uses precisely
the first exit after installing the indexed site. -/
theorem coarse_width_lag_position_split (L : Layout R) (p : ℝ) (profile : CapProfile)
    (k n : ℕ) (hn : n ∈ widthSites L k) {w : Ambient 2 × Path (Ambient 3)}
    (h : NodeIndex → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hSlope : ∀ i : TriangleIndex, ∀ x y, |markedHeight h (.inl i) x-markedHeight h (.inl i) y| ≤
      (Certificate.slope:ℝ)*dist x y) :
    let D := horizontalRoot (graft p profile L.numbered.site)
    let pre := preWidth p profile L k
    let post := fluidStage p profile L.numbered.site (n+1)
    let Q := (L.numbered.site n).placement
    exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤ →
    rootStageContinuation pre w ∉ coneExcursion D ((Certificate.eta : ℝ)*octadicScale k) →
    rootObservation D w ∈ lateChildWindows h Q j →
    projectedHit pre Q w ∈ ringInnerBand (19*octadicScale j+(Certificate.eta : ℝ)) ∨
    projectedHit pre Q w ∈ ringOuterBand (Certificate.eta : ℝ) ∨
    (j < 56 ∧ projectedHit pre Q w ∈ square (Certificate.d : ℝ)) ∨
    (j < 56 ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square (Certificate.d : ℝ)) ∨
    (56 ≤ j ∧ projectedHit pre Q w ∈
      square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) \ square ((Certificate.a : ℝ)-5*(Certificate.eta : ℝ))) ∨
    (56 ≤ j ∧ projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ))) := by
  dsimp only
  intro hFin hGood hLag
  have hExp := (mem_widthSites_iff L k n).mp hn
  have hPre := preWidth_at_site_subset_post p profile L n
  rw [hExp] at hPre
  have hPost : fluidStage p profile L.numbered.site (n+1) ⊆
      horizontalRoot (graft p profile L.numbered.site) := by
    rw [← fluidStage_union]
    exact subset_iUnion _ (n+1)
  have hD : IsOpen (horizontalRoot (graft p profile L.numbered.site)) := by
    rw [← fluidStage_union]
    exact isOpen_iUnion (fluidStage_open p profile L.numbered.site)
  exact coarse_lag_position_split hD hPre hPost _ hFin (hExp.symm ▸ hGood) h hj hSlope hLag

end ABG4.WidthAgeGeometry
