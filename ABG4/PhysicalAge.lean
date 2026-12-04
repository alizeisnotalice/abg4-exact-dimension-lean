module

public import ABG4.OrientedFacetWindows
public import ABG4.ConeExit
public import ABG4.RootEntrance
public import Harmonic.LocalExitComparison
public import Harmonic.OrthogonalProjection

@[expose] public section
namespace ABG4.PhysicalAge
open Set Metric Filter MeasureTheory Harmonic PhysicalStage OctadicWhitney RoundedGenerator
  OrientedFacetWindows SixFaces
open scoped ENNReal NNReal

/-- A late accepted square has a nearby point of the same facet's boundary.
The immediately coarser square fails the actual intrinsic Whitney test. -/
theorem late_square_near_facet_edge {origin : Ambient 2} {V : Set (Ambient 2)}
    {q : Square} (hq : Maximal origin V q) {j : ℕ} (hj : 1 ≤ j) (hlag : j < q.level)
    {x : Ambient 2} (hx : x ∈ closedSquare origin q) :
    ∃ y ∈ frontier V, dist x y < 19 * octadicScale j := by
  classical
  let k := q.level - 1
  have hk : 1 ≤ k := by omega
  have hkq : k < q.level := by omega
  obtain ⟨z, hz, v, hv, hdist⟩ : ∃ z ∈ closedSquare origin (ancestor q k), ∃ v ∉ V,
      dist z v < 10 * Real.sqrt 3 * octadicScale k := by
    have hfail := hq.2 k hkq
    unfold Admissible at hfail
    have hlevel : (ancestor q k).level = k := rfl
    rw [hlevel] at hfail
    push Not at hfail
    exact hfail hk
  have hxCoarse := closedSquare_subset_ancestor origin hkq.le hx
  have hnear := dist_le_diameter hxCoarse hz
  change dist x z ≤ Real.sqrt 2 * octadicScale k at hnear
  have hproper : V ≠ univ := fun heq => hv (heq ▸ mem_univ v)
  obtain ⟨y, hy, hmin⟩ := exists_mem_frontier_infDist_compl_eq_dist (hq.1.subset hx) hproper
  have hlower : dist x y ≤ dist x v := by rw [← hmin]; exact infDist_le_dist_of_mem hv
  have h3 : Real.sqrt 3 < (7/4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 < (3/2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hc : (10 * Real.sqrt 3 + Real.sqrt 2) < (19 : ℝ) := by linarith
  refine ⟨y, hy, hlower.trans_lt ?_⟩
  calc
    dist x v ≤ dist x z + dist z v := dist_triangle _ _ _
    _ < (10 * Real.sqrt 3 + Real.sqrt 2) * octadicScale k := by
      rw [add_mul]
      linarith only [hdist, hnear]
    _ < 19 * octadicScale k :=
      mul_lt_mul_of_pos_right hc (octadicScale_pos _)
    _ ≤ 19 * octadicScale j :=
      mul_le_mul_of_nonneg_left (width_antitone (by omega)) (by norm_num)

/-- The root-scale distance from a terminal point in the complete oriented
child window to a physical edge of its parent facet. Its bound uses the
relative depth of the next site and the parent's physical width. -/
theorem late_child_window_near_marked_edge (h : NodeIndex → ℝ) (i : FacetIndex)
    {q : Square} (hq : q ∈ catalog h i) {j : ℕ} (hj : 1 ≤ j) (hlag : j < q.level)
    (parent : OctadicPlacement) {x : Ambient 3} (hx : x ∈ parent.chart '' window h i q) :
    ∃ y ∈ frontier (markedCell i),
      dist x (parent.place (graphLift (markedHeight h i) y)) <
        25 * octadicScale j * octadicScale parent.exponent := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
  have hproj := openSquare_subset_closedSquare _ _ (intrinsicWindow_projection hz)
  obtain ⟨y, hy, hxy⟩ := late_square_near_facet_edge hq hj hlag hproj
  let e := planarChart (markedHeight h i) (firstVertex i)
  have hy' : e y ∈ frontier (markedCell i) := by
    apply frontier_interior_subset
    change y ∈ e ⁻¹' frontier (interior (markedCell i))
    rw [e.preimage_frontier]
    exact hy
  have hp0 (x : Ambient 2) : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
  have hp1 (x : Ambient 2) : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
  have hp2 (x : Ambient 2) : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  have hv : dist z (planeEmbed (dropLast z)) = |z.ofLp 2| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    have h0 : (dropLast z).ofLp 0 = z.ofLp 0 := rfl
    have h1 : (dropLast z).ofLp 1 = z.ofLp 1 := rfl
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
    simp [hp0, hp1, hp2, h0, h1]
  have hflat : dist (planeEmbed (dropLast z)) (planeEmbed y) = dist (dropLast z) y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [hp0, hp1, hp2]
  have hw := intrinsicWindow_height hz
  have hwidth : octadicScale q.level ≤ octadicScale j := width_antitone hlag.le
  refine ⟨e y, hy', ?_⟩
  change dist (parent.place (frameAt (markedHeight h i) (firstVertex i) z))
    (parent.place (graphLift (markedHeight h i) (e y))) < _
  rw [show graphLift (markedHeight h i) (e y) = frameAt (markedHeight h i) (firstVertex i) (planeEmbed y)
      from (frame_aligned (markedHeight h i) (firstVertex i) y).symm,
    OctadicPlacement.dist_place, (frameAt_isometry (markedHeight h i) (firstVertex i)).dist_eq,
    mul_comm (octadicScale parent.exponent)]
  apply mul_lt_mul_of_pos_right _ (octadicScale_pos _)
  have hd := dist_triangle z (planeEmbed (dropLast z)) (planeEmbed y)
  rw [hv, hflat] at hd
  linarith only [hd, hw, hxy, hwidth, (octadicScale_pos j).le]

/-- Excursions of a fresh continuation up to and including its terminal
exit. Rational sampling gives a Borel event. -/
noncomputable def coneExcursion (D : Set (Ambient 3)) (r : ℝ) :
    Set (Ambient 3 × Path (Ambient 3)) :=
  {w | ∃ q : ℚ, r < dist
    (let path := translatePath w.1 w.2
     path (min (Real.toNNReal (q : ℝ)) (exitTime D path).toNNReal)) w.1}

theorem measurableSet_coneExcursion {D : Set (Ambient 3)} (hD : IsOpen D) (r : ℝ) :
    MeasurableSet (coneExcursion D r) := by
  let path (w : Ambient 3 × Path (Ambient 3)) := translatePath w.1 w.2
  have hpath : Measurable path := measurable_translatePath
  have htime : Measurable (fun w => (exitTime D (path w)).toNNReal) :=
    ((measurable_exitTime hD).comp hpath).ennreal_toNNReal
  have hEq : coneExcursion D r = ⋃ q : ℚ, {w | r < dist
      (path w (min (Real.toNNReal (q : ℝ)) (exitTime D (path w)).toNNReal)) w.1} := by
    ext w
    simp [coneExcursion, path]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro q
  apply measurableSet_lt measurable_const
  exact (continuous_eval.measurable.comp
    (hpath.prodMk (measurable_const.min htime))).dist measurable_fst

/-- On the complement of the sampled event every point of the continuation
up to and including its terminal exit stays within the prescribed distance. -/
theorem dist_le_of_not_coneExcursion {D : Set (Ambient 3)} {r : ℝ}
    {x : Ambient 3} {γ : Path (Ambient 3)} (hn : (x, γ) ∉ coneExcursion D r)
    {s : Time} (hs : s ≤ (exitTime D (translatePath x γ)).toNNReal) :
    dist (translatePath x γ s) x ≤ r := by
  let p := translatePath x γ
  let T := (exitTime D p).toNNReal
  let K : Set Time := {v | dist (p (min v T)) x ≤ r}
  have hc : IsClosed K := isClosed_le
    ((p.continuous.comp (continuous_id.min continuous_const)).dist continuous_const) continuous_const
  have hRat : DenseRange (fun q : ℚ => Real.toNNReal (q : ℝ)) :=
    (show Function.Surjective Real.toNNReal from fun t => ⟨(t : ℝ), by simp⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hSub : range (fun q : ℚ => Real.toNNReal (q : ℝ)) ⊆ K := by
    rintro _ ⟨q, rfl⟩
    exact le_of_not_gt fun h => hn ⟨q, h⟩
  have hm := (hc.closure_subset_iff.2 hSub) (hRat s)
  change dist (p (min s T)) x ≤ r at hm
  rw [min_eq_left hs] at hm
  exact hm

private theorem harmonicMeasure_rotate_apply (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {D S : Set (Ambient 3)} (hD : IsOpen D) (hS : MeasurableSet S) (x : Ambient 3) :
    harmonicMeasure (L ⁻¹' D) x (L ⁻¹' S) = harmonicMeasure D (L x) S := by
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let rows (i : Fin 3) := L.symm (basis i)
  have hrows : Orthonormal ℝ rows := by
    classical
    simp only [orthonormal_iff_ite, rows, LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.1 basis.orthonormal
  have hProj (y : Ambient 3) : rowProjection rows y = L y := by
    ext i
    rw [rowProjection_apply]
    change inner ℝ (L.symm (basis i)) y = (L y) i
    rw [← L.inner_map_map (L.symm _) y, L.apply_symm_apply, EuclideanSpace.basisFun_inner]
  let F := rowProjectionPath rows
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t => by
    change Measurable (fun γ : Path (Ambient 3) => rowProjection rows (γ t))
    simp_rw [hProj]
    exact L.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hτ (γ : Path (Ambient 3)) : exitTime D (F γ) = exitTime (L ⁻¹' D) γ := by
    unfold exitTime
    have hOut : outsideTimes D (F γ) = outsideTimes (L ⁻¹' D) γ := by
      ext t
      change (rowProjection rows (γ t) ∉ D) ↔ (L (γ t) ∉ D)
      rw [hProj]
    rw [hOut]
  have hPoint (γ : Path (Ambient 3)) :
      exitPoint D (F γ) = L (exitPoint (L ⁻¹' D) γ) := by
    unfold exitPoint
    rw [hτ]
    exact hProj _
  rw [harmonicMeasure_apply_eq_exitEvent x (hD.preimage L.continuous) (L.continuous.measurable hS),
    harmonicMeasure_apply_eq_exitEvent (L x) hD hS]
  have hMap : (euclideanWiener 3 x).map F = euclideanWiener 3 (L x) := by
    simpa only [hProj] using map_rowProjectionPath_euclideanWiener hrows x
  rw [← hMap, Measure.map_apply hF (measurableSet_exitEvent hD hS)]
  congr 1
  ext γ
  change (exitTime (L ⁻¹' D) γ ≠ ⊤ ∧ L (exitPoint (L ⁻¹' D) γ) ∈ S) ↔
    (exitTime D (F γ) ≠ ⊤ ∧ exitPoint D (F γ) ∈ S)
  rw [hτ, hPoint]

private theorem cone_window_escape_bound {D : Set (Ambient 3)} (hD : IsOpen D)
    (x apex : Ambient 3) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) {r : ℝ} (hr : 0 < r)
    (hnear : dist x apex ≤ r*octadicScale 24)
    (ha : apex ∉ D) (hcone : D ∩ ball apex (r/2) ⊆ L ⁻¹' Cone.coneSector (L apex)) :
    euclideanWiener 3 0 (Prod.mk x ⁻¹' coneExcursion D r) ≤ ENNReal.ofReal (Certificate.theta : ℝ) := by
  let U := D ∩ ball apex (r/2)
  have hU : IsOpen U := hD.inter isOpen_ball
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have hscale : octadicScale 24 < 1/2 := by norm_num [octadicScale]
  have hstart : dist x apex < r/2 := hnear.trans_lt (by
    simpa only [div_eq_mul_inv, one_mul] using mul_lt_mul_of_pos_left hscale hr)
  by_cases hx : x ∈ D
  · have hxU : x ∈ U := ⟨hx, mem_ball.mpr hstart⟩
    let outer := {y : Ambient 3 | r/2 ≤ dist y apex}
    have houter : MeasurableSet outer := (isClosed_le continuous_const
      (continuous_id.dist continuous_const)).measurableSet
    let V := L '' U
    let outside := {y : Ambient 3 | r/2 ≤ dist y (L apex)}
    have hV : IsOpen V := L.toHomeomorph.isOpenMap _ hU
    have hVb : Bornology.IsBounded V := isBounded_ball.subset
      (show V ⊆ ball (L apex) (r/2) from by
        rintro _ ⟨y, hy, rfl⟩
        exact mem_ball.mpr (L.isometry.dist_eq y apex ▸ mem_ball.mp hy.2))
    have hVpos : L x ∈ V := mem_image_of_mem _ hxU
    have hVApex : L apex ∉ V := by
      rintro ⟨y, hy, he⟩
      exact ha (L.injective he ▸ hy.1)
    have hVSector : V ⊆ Cone.coneSector (L apex) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hcone hy
    have hcharge := Cone.exit_charge_in_punctured_cone hV hVb (L apex) (L x) hVpos
      hVApex hVSector (r/2) (half_pos hr) (by
        rw [L.isometry.dist_eq]
        apply (div_le_iff₀ (half_pos hr)).2
        calc
          _ ≤ r*octadicScale 24 := hnear
          _ ≤ (4/8^24)*(r/2) := by
            rw [show (4/8^24:ℝ)*(r/2) = r*(2/8^24) by ring]
            exact mul_le_mul_of_nonneg_left (by norm_num [octadicScale]) hr.le)
    have hOutside : MeasurableSet outside := (isClosed_le continuous_const
      (continuous_id.dist continuous_const)).measurableSet
    have hRotated : harmonicMeasure U x outer = harmonicMeasure V (L x) outside := by
      rw [← harmonicMeasure_rotate_apply L hV hOutside]
      have hD : L ⁻¹' V = U := preimage_image_eq _ L.injective
      have hS : L ⁻¹' outside = outer := by
        ext y
        change r/2 ≤ dist (L y) (L apex) ↔ r/2 ≤ dist y apex
        rw [L.isometry.dist_eq]
      rw [hD, hS]
    have hFinite := euclideanWiener_ae_finiteExit (by decide) x hUb
    let bad := {γ : Path (Ambient 3) | (x, γ) ∈ coneExcursion D r}
    let badShift := {p : Path (Ambient 3) | (x, translatePath (-x) p) ∈ coneExcursion D r}
    have hbShift : MeasurableSet badShift := (measurableSet_coneExcursion hD r).preimage
      (measurable_const.prodMk (measurable_translatePath.comp
        (measurable_const.prodMk measurable_id)))
    have hUndo (p : Path (Ambient 3)) : translatePath x (translatePath (-x) p) = p := by
      ext t
      simp
    have hUndo' (p : Path (Ambient 3)) : translatePath (-x) (translatePath x p) = p := by
      ext t
      simp
    have hm : Measurable (translatePath x) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    have hBadLaw : euclideanWiener 3 0 bad = euclideanWiener 3 x badShift := by
      rw [← map_translatePath_euclideanWiener x, Measure.map_apply hm hbShift]
      congr 1
      ext p
      change (x, p) ∈ coneExcursion D r ↔ (x, translatePath (-x) (translatePath x p)) ∈ coneExcursion D r
      rw [hUndo']
    change euclideanWiener 3 0 bad ≤ _
    rw [hBadLaw]
    have hsubset : badShift ≤ᵐ[euclideanWiener 3 x] (exitPoint U ⁻¹' outer) := by
      filter_upwards [euclideanWiener_ae_start x, hFinite] with p hp hf hbad
      obtain ⟨q, hq⟩ := hbad
      rw [hUndo] at hq
      let s : Time := min (Real.toNNReal (q : ℝ)) (exitTime D p).toNNReal
      change r < dist (p s) x at hq
      have hout : p s ∉ closedBall apex (r/2) := by
        intro h
        have ht := dist_triangle (p s) apex x
        rw [dist_comm apex x] at ht
        linarith [mem_closedBall.mp h]
      have hUs : exitTime U p ≤ (s : ℝ≥0∞) := (exitTime_le_iff_exists hU p s).2
        ⟨s, le_rfl, fun h => hout (ball_subset_closedBall h.2)⟩
      have hclose : exitPoint U p ∈ closedBall apex (r/2) :=
        isClosed_closedBall.closure_subset_iff.2
          (inter_subset_right.trans ball_subset_closedBall)
          (frontier_subset_closure (exitPoint_mem_frontier hU (hp ▸ hxU) hf))
      have hUs' : exitTime U p < (s : ℝ≥0∞) := by
        apply lt_of_le_of_ne hUs
        intro he
        apply hout
        simpa [exitPoint, he] using hclose
      have hsD : (s : ℝ≥0∞) ≤ exitTime D p :=
        (ENNReal.coe_le_coe.mpr (min_le_right _ _)).trans ENNReal.coe_toNNReal_le_self
      have hIn : exitPoint U p ∈ D := by
        by_contra hn
        have hle := (exitTime_le_iff_exists hD p (exitTime U p).toNNReal).2
          ⟨_, le_rfl, hn⟩
        rw [ENNReal.coe_toNNReal hf] at hle
        exact ((hUs'.trans_le hsD).not_ge hle)
      change r/2 ≤ dist (exitPoint U p) apex
      apply le_of_not_gt
      intro hi
      have hfront := exitPoint_mem_frontier hU (hp ▸ hxU) hf
      have hn : exitPoint U p ∉ interior U := hfront.2
      exact hn (hU.interior_eq.symm ▸ (show exitPoint U p ∈ U from ⟨hIn, mem_ball.mpr hi⟩))
    have hmeas : euclideanWiener 3 x (exitPoint U ⁻¹' outer) = harmonicMeasure U x outer := by
      rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hFinite,
        Measure.map_apply (measurable_exitPoint hU) houter]
    have hlt : harmonicMeasure U x outer ≠ ⊤ := by
      let := harmonicMeasure_isProbabilityMeasure (by decide : 0 < 3) x hU hUb
      exact measure_ne_top _ _
    have hR : harmonicMeasure U x outer ≤ ENNReal.ofReal (390625 / 134971226324992) := by
      rw [← ENNReal.ofReal_toReal hlt]
      rw [hRotated]
      exact ENNReal.ofReal_le_ofReal hcharge
    calc
      _ ≤ euclideanWiener 3 x (exitPoint U ⁻¹' outer) := measure_mono_ae hsubset
      _ = harmonicMeasure U x outer := hmeas
      _ ≤ ENNReal.ofReal (390625 / 134971226324992) := hR
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num [Certificate.theta])
  · have hz : ∀ᵐ γ ∂euclideanWiener 3 (0 : Ambient 3),
        γ ∉ Prod.mk x ⁻¹' coneExcursion D r := by
      filter_upwards [euclideanWiener_ae_start (0 : Ambient 3)] with γ hγ hbad
      have h₀ : translatePath x γ 0 = x := by simp [hγ]
      have hclock : exitTime D (translatePath x γ) = 0 := by
        apply le_antisymm _ bot_le
        exact (exitTime_le_iff_exists hD (translatePath x γ) 0).2 ⟨0, le_rfl, (by rw [h₀]; exact hx)⟩
      obtain ⟨q, hq⟩ := hbad
      change r < dist (translatePath x γ
        (min (Real.toNNReal (q : ℝ)) (exitTime D (translatePath x γ)).toNNReal)) x at hq
      simp [hclock, h₀, not_lt_of_ge hr.le] at hq
    have hzero : euclideanWiener 3 0 (Prod.mk x ⁻¹' coneExcursion D r) = 0 := by
      simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hz
    rw [hzero]
    exact zero_le

/-- The continued path after the actual exit at the chosen physical stage,
in the common root-plane experiment. -/
noncomputable def rootStageContinuation (stage : Set (Ambient 3))
    (w : Ambient 2 × Path (Ambient 3)) : Ambient 3 × Path (Ambient 3) :=
  let p := translatePath (planeEmbed w.1) w.2
  (exitPoint stage p, futurePath (exitTime stage p).toNNReal p)

theorem measurable_rootStageContinuation {stage : Set (Ambient 3)} (hS : IsOpen stage) :
    Measurable (rootStageContinuation stage) := by
  let observe (p : Path (Ambient 3)) :=
    (exitPoint stage p, futurePath (exitTime stage p).toNNReal p)
  have hm : Measurable observe := (measurable_exitPoint hS).prodMk
    (measurable_futurePath_stopped ((measurable_exitTime hS).ennreal_toNNReal))
  exact hm.comp (measurable_translatePath.comp
    (((continuous_planeEmbed 2).measurable.comp measurable_fst).prodMk measurable_snd))

/-- Under the physical entrance mixture, a failed cone test is charged
once to the observable incoming stage mass. The apex may depend on the
observed point without any measurable choice of apex. -/
theorem root_cone_excursion_charge {D stage : Set (Ambient 3)} (hD : IsOpen D)
    (hS : IsOpen stage) {a : ℝ} (below : ∀ y ∈ stage, a ≤ y.ofLp 2)
    {eligible : Set (Ambient 3)} (hE : MeasurableSet eligible) {r : ℝ} (hr : 0 < r)
    (near : ∀ x ∈ eligible, ∃ apex ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
      dist x apex ≤ r*octadicScale 24 ∧ D ∩ ball apex (r/2) ⊆ L ⁻¹' Cone.coneSector (L apex)) :
    rootExperiment ((rootObservation stage ⁻¹' eligible) ∩
      (rootStageContinuation stage ⁻¹' coneExcursion D r)) ≤
      ENNReal.ofReal (Certificate.theta : ℝ) * rootExperiment (rootObservation stage ⁻¹' eligible) := by
  let E := (rootObservation stage ⁻¹' eligible) ∩
    (rootStageContinuation stage ⁻¹' coneExcursion D r)
  have hEvent : MeasurableSet E :=
    (measurable_rootObservation hS hE).inter
      (measurable_rootStageContinuation hS (measurableSet_coneExcursion hD r))
  rw [rootObservation_marginal hS below hE]
  conv_lhs => change rootExperiment E
  have hmarginal : Measurable (fun x : Ambient 2 => harmonicMeasure stage (planeEmbed x) eligible) :=
    (measurable_harmonicMeasure_apply hS hE).comp (continuous_planeEmbed 2).measurable
  rw [rootExperiment, Measure.prod_apply hEvent, ← lintegral_const_mul _ hmarginal]
  apply lintegral_mono
  intro x
  let A : Set (Path (Ambient 3)) := {γ | exitPoint stage γ ∈ eligible ∧
    (exitPoint stage γ, futurePath (exitTime stage γ).toNNReal γ) ∈ coneExcursion D r}
  have hA : MeasurableSet A := (measurable_exitPoint hS hE).inter
    (((measurable_exitPoint hS).prodMk
      (measurable_futurePath_stopped ((measurable_exitTime hS).ennreal_toNNReal)))
      (measurableSet_coneExcursion hD r))
  have hm : Measurable (translatePath (planeEmbed x)) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hP : euclideanWiener 3 0 (Prod.mk x ⁻¹' E) = euclideanWiener 3 (planeEmbed x) A := by
    rw [← map_translatePath_euclideanWiener (planeEmbed x), Measure.map_apply hm hA]
    rfl
  change euclideanWiener 3 0 (Prod.mk x ⁻¹' E) ≤ _
  rw [hP]
  have h := eligible_continuation_bound_above_plane (planeEmbed x) stage hS a below
    eligible hE (coneExcursion D r) (measurableSet_coneExcursion hD r) univ
    (ENNReal.ofReal (Certificate.theta : ℝ)) (fun y hy => by
      obtain ⟨z, hz, L, hyz, hc⟩ := near y hy
      exact cone_window_escape_bound hD y z L hr hyz hz hc)
  simpa only [univ_inter] using h

theorem stage_observations_close {D stage middle : Set (Ambient 3)}
    (hD : IsOpen D) (hs : stage ⊆ middle) (hm : middle ⊆ D)
    {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    {r : ℝ} (good : rootStageContinuation stage w ∉ coneExcursion D r) :
    dist (rootObservation middle w) (rootObservation stage w) ≤ r := by
  let p := translatePath (planeEmbed w.1) w.2
  let S := (exitTime stage p).toNNReal
  let M := (exitTime middle p).toNNReal
  let T := (exitTime D p).toNNReal
  let fresh := futurePath S p
  let resumed := translatePath (p S) fresh
  have hsm := exitTime_mono_domain hs p
  have hmd := exitTime_mono_domain hm p
  have hmf : exitTime middle p ≠ ⊤ := ne_top_of_le_ne_top hfin hmd
  have hsf : exitTime stage p ≠ ⊤ := ne_top_of_le_ne_top hmf hsm
  have hSM : S ≤ M := ENNReal.toNNReal_mono hmf hsm
  have hMT : M ≤ T := ENNReal.toNNReal_mono hfin hmd
  have hRes (t : Time) : resumed t = p (S + t) := by
    change translatePath (p S) (futurePath S p) t = _
    rw [translatePath_apply, futurePath_apply, add_comm (p S), sub_add_cancel]
  have ht : (T : ℝ≥0∞) = exitTime D p := ENNReal.coe_toNNReal hfin
  have hExit : p T ∉ D := by
    obtain ⟨s, hst, hexit⟩ := (exitTime_le_iff_exists hD p T).1 ht.ge
    have hTS : T ≤ s := by
      have h := (exitTime_le_iff_exists hD p s).2 ⟨s, le_rfl, hexit⟩
      rwa [← ht, ENNReal.coe_le_coe] at h
    rwa [le_antisymm hTS hst]
  have hOutside : resumed (T - S) ∉ D := by
    rwa [hRes, add_tsub_cancel_of_le (hSM.trans hMT)]
  have hResume_le := (exitTime_le_iff_exists hD resumed (T - S)).2
    ⟨_, le_rfl, hOutside⟩
  have hResumeFin : exitTime D resumed ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hResume_le
  have hResume : T - S ≤ (exitTime D resumed).toNNReal := by
    obtain ⟨s, hsR, hsD⟩ := (exitTime_le_iff_exists hD resumed
      (exitTime D resumed).toNNReal).1 (ENNReal.coe_toNNReal hResumeFin).ge
    have h := (exitTime_le_iff_exists hD p (S + s)).2 ⟨_, le_rfl, hRes s ▸ hsD⟩
    rw [← ht, ENNReal.coe_le_coe] at h
    exact (tsub_le_iff_right.mpr (add_comm S s ▸ h)).trans hsR
  have hstep : M-S ≤ (exitTime D resumed).toNNReal :=
    (tsub_le_tsub_right hMT S).trans hResume
  have hd := dist_le_of_not_coneExcursion
    (show (p S, fresh) ∉ coneExcursion D r from good) hstep
  change dist (resumed (M-S)) (p S) ≤ r at hd
  rw [hRes, add_tsub_cancel_of_le hSM] at hd
  unfold rootObservation exitPoint
  exact hd

/-- In a late child cylinder, a successful post-site return moves the
observed exit into the edge tube of radius `(25·8⁻ʲ)t + r`. -/
theorem root_late_child_post_site_edge {D stage : Set (Ambient 3)} (hD : IsOpen D)
    (hSD : stage ⊆ D) {w : Ambient 2 × Path (Ambient 3)}
    (hfin : exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤)
    {r : ℝ} (good : rootStageContinuation stage w ∉ coneExcursion D r)
    (h : NodeIndex → ℝ) (i : FacetIndex) {q : Square}
    (hq : q ∈ catalog h i) {j : ℕ} (hj : 1 ≤ j) (hlag : j < q.level)
    (parent : OctadicPlacement)
    (hTerminal : rootObservation D w ∈ parent.chart '' window h i q) :
    ∃ y ∈ frontier (markedCell i),
      dist (rootObservation stage w) (parent.place (graphLift (markedHeight h i) y)) <
        25 * octadicScale j * octadicScale parent.exponent + r := by
  obtain ⟨y, hy, hd⟩ := late_child_window_near_marked_edge h i hq hj hlag parent hTerminal
  have hclose := stage_observations_close hD hSD Subset.rfl hfin good
  rw [dist_comm] at hclose
  exact ⟨y, hy, (dist_triangle _ (rootObservation D w) _).trans_lt (by linarith)⟩

/-- The complete child windows at relative levels greater than `j`
in the prescribed R42 oriented catalog. -/
noncomputable def lateChildWindows (h : NodeIndex → ℝ) (parent : OctadicPlacement) (j : ℕ) :
    Set (Ambient 3) :=
  {x | ∃ i q, q ∈ catalog h i ∧ j < q.level ∧ x ∈ parent.chart '' window h i q}

theorem isOpen_lateChildWindows (h : NodeIndex → ℝ) (parent : OctadicPlacement) (j : ℕ) :
    IsOpen (lateChildWindows h parent j) := by
  have hEq : lateChildWindows h parent j =
      ⋃ i : FacetIndex, ⋃ q : {q : Square | q ∈ catalog h i ∧ j < q.level},
        parent.chart '' window h i q := by
    ext x
    simp only [lateChildWindows, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨i, q, hCat, hLag, hx⟩
      exact ⟨i, q, ⟨hCat, hLag⟩, hx⟩
    · rintro ⟨i, q, ⟨hCat, hLag⟩, hx⟩
      exact ⟨i, q, hCat, hLag, hx⟩
  rw [hEq]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro q
  apply parent.chart.isOpenMap
  rw [window_eq_placement_image]
  exact (windowPlacement h i q).chart.isOpenMap _ isOpen_horizontalPyramid

/-- The union of the open physical tubes around the marked lifted edges. -/
noncomputable def markedEdgeTube (h : NodeIndex → ℝ) (parent : OctadicPlacement) (r : ℝ) :
    Set (Ambient 3) :=
  ⋃ i : FacetIndex, ⋃ y : frontier (markedCell i),
    ball (parent.place (graphLift (markedHeight h i) y)) r

theorem isOpen_markedEdgeTube (h : NodeIndex → ℝ) (parent : OctadicPlacement) (r : ℝ) :
    IsOpen (markedEdgeTube h parent r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- Pull an observed hit into the site's coordinates and test whether
its horizontal projection lies in a marked edge strip. -/
noncomputable def projectedEdgeStrip (parent : OctadicPlacement) (r : ℝ) :
    Set (Ambient 3) :=
  (fun x => dropLast (parent.chart.symm x)) ⁻¹'
    (⋃ i : FacetIndex, ⋃ y : frontier (markedCell i), ball (y : Ambient 2) r)

theorem isOpen_projectedEdgeStrip (parent : OctadicPlacement) (r : ℝ) :
    IsOpen (projectedEdgeStrip parent r) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).preimage
    ((continuous_dropLast 2).comp parent.chart.symm.continuous)

private theorem projection_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2 x y, Fin.sum_univ_two, Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2 + dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _ + dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem markedEdgeTube_subset_projected (h : NodeIndex → ℝ) (parent : OctadicPlacement)
    (r : ℝ) : markedEdgeTube h parent (r * octadicScale parent.exponent) ⊆
      projectedEdgeStrip parent r := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp hi
  let edge := graphLift (markedHeight h i) (y : Ambient 2)
  have hClose : dist x (parent.place edge) < r * octadicScale parent.exponent := mem_ball.mp hy
  have hSame := parent.dist_place (parent.chart.symm x) edge
  rw [show parent.place (parent.chart.symm x) = x from parent.chart.apply_symm_apply x] at hSame
  rw [hSame, mul_comm r] at hClose
  have hu := projection_dist_le (parent.chart.symm x) edge
  rw [show dropLast edge = (y : Ambient 2) from dropLast_graphLift _ _] at hu
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨y, mem_ball.mpr
    (hu.trans_lt ((mul_lt_mul_iff_right₀ (octadicScale_pos parent.exponent)).mp hClose))⟩⟩

private theorem rootExit_finite {D : Set (Ambient 3)} (hD : IsOpen D) {a : ℝ}
    (below : ∀ y ∈ D, a ≤ y.ofLp 2) :
    ∀ᵐ w ∂rootExperiment, exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤ := by
  let path (w : Ambient 2 × Path (Ambient 3)) := translatePath (planeEmbed w.1) w.2
  have hm : Measurable path := measurable_translatePath.comp
    (((continuous_planeEmbed 2).measurable.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {w | exitTime D (path w) ≠ ⊤} :=
    ((measurable_exitTime hD).comp hm) (measurableSet_singleton ⊤).compl
  apply (Measure.ae_prod_iff_ae_ae hs).2
  apply Eventually.of_forall
  intro x
  have htx : Measurable (translatePath (planeEmbed x)) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hf := euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) 2 below
  rw [← map_translatePath_euclideanWiener (planeEmbed x)] at hf
  exact (ae_map_iff htx.aemeasurable ((measurable_exitTime hD) (measurableSet_singleton ⊤).compl)).mp hf

/-- The local translated-cone geometry used by the escape test. The true
boundary center and the lowered apex have separate displacement budgets. -/
def NearTranslatedCone (D : Set (Ambient 3)) (r δ : ℝ) (x : Ambient 3) : Prop :=
  ∃ center ∈ frontier D, ∃ apex ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
    dist x center ≤ δ ∧ dist center apex ≤ (r/2)*octadicScale 24 ∧
      D ∩ ball center r ⊆ L ⁻¹' Cone.coneSector (L apex)

private theorem nearTranslatedCone_window {D : Set (Ambient 3)} {r δ : ℝ}
    (hr : 0 < r) (hδ : δ ≤ (r/2)*octadicScale 24) {x : Ambient 3}
    (h : NearTranslatedCone D r δ x) :
    ∃ apex ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3, dist x apex ≤ r*octadicScale 24 ∧
      D ∩ ball apex (r/2) ⊆ L ⁻¹' Cone.coneSector (L apex) := by
  obtain ⟨center, _, apex, ha, L, hxc, hca, hcone⟩ := h
  refine ⟨apex, ha, L, ?_, ?_⟩
  · calc
      _ ≤ dist x center + dist center apex := dist_triangle _ _ _
      _ ≤ _ := by linarith only [hxc, hca, hδ]
  · intro y hy
    apply hcone
    refine ⟨hy.1, mem_ball.mpr ?_⟩
    have hca' : dist apex center ≤ r/2 := by
      rw [dist_comm]
      exact hca.trans (mul_le_of_le_one_right (half_pos hr).le (by norm_num [octadicScale]))
    have ht := dist_triangle y apex center
    linarith only [ht, hca', mem_ball.mp hy.2]

/-- The coarse failure charge at the stage immediately before a width
group. Its mass is relative to the whole eligible pre-group region and
can therefore be used once for that group at a fixed age. -/
theorem physical_pre_group_excursion_charge (p : ℝ) (positive : CapProfile)
    (sites : ℕ → Site) (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid)
    (m k : ℕ) {eligible : Set (Ambient 3)} (hE : MeasurableSet eligible) :
    let D := horizontalRoot (graft p positive sites)
    let pre := fluidStage p positive sites m
    let t := octadicScale k
    let r := (Certificate.eta : ℝ) * t
    (∀ x ∈ eligible, NearTranslatedCone D r (20 * (Certificate.eps : ℝ) * t) x) →
    rootExperiment ((rootObservation pre ⁻¹' eligible) ∩
      (rootStageContinuation pre ⁻¹' coneExcursion D r)) ≤
      ENNReal.ofReal (Certificate.theta : ℝ) * rootExperiment (rootObservation pre ⁻¹' eligible) := by
  dsimp only
  intro near
  let D := horizontalRoot (graft p positive sites)
  let t := octadicScale k
  let r := (Certificate.eta : ℝ) * t
  have hDO : IsOpen D := by
    rw [show D = ⋃ m, fluidStage p positive sites m from (fluidStage_union _ _ _).symm]
    exact isOpen_iUnion (fluidStage_open p positive sites)
  have ht : 0 < t := octadicScale_pos _
  have hr : 0 < r := mul_pos (by norm_num [Certificate.eta]) ht
  have hscale : 20 * (Certificate.eps : ℝ) * t ≤ (r/2)*octadicScale 24 := by
    calc
      _ ≤ (((Certificate.eta : ℝ)/2)*octadicScale 24)*t := mul_le_mul_of_nonneg_right
        (by norm_num [Certificate.eps, Certificate.eta, octadicScale]) ht.le
      _ = _ := by dsimp [r]; ring
  exact root_cone_excursion_charge hDO (fluidStage_open p positive sites m)
    (horizontalRoot_bounded_below (graftStage_subset_horizontalPyramid p positive sites inside m))
    hE hr (fun x hx => nearTranslatedCone_window hr hscale (near x hx))

/-- The fine-return part of the physical age estimate at one site.
A terminal hit in any late child window is paid by post-site projected strip
mass and one cone charge on the eligible post-site mass. The cone
hypothesis concerns the observable post-site position. -/
theorem physical_post_site_age_bound (p : ℝ) (positive : CapProfile) (sites : ℕ → Site)
    (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid)
    (n : ℕ) (h : NodeIndex → ℝ) {j : ℕ} (hj : 56 ≤ j)
    {eligible : Set (Ambient 3)} (hE : MeasurableSet eligible) :
    let D := horizontalRoot (graft p positive sites)
    let post := fluidStage p positive sites (n+1)
    let parent := (sites n).placement
    let t := octadicScale parent.exponent
    let r := (Certificate.rho : ℝ) * t
    (∀ x ∈ eligible, NearTranslatedCone D r
      (20 * (Certificate.eps : ℝ) * (Certificate.tau : ℝ) * t) x) →
    rootExperiment ((rootObservation D ⁻¹' lateChildWindows h parent j) ∩
      (rootObservation post ⁻¹' eligible)) ≤
      ENNReal.ofReal (Certificate.theta : ℝ) * rootExperiment (rootObservation post ⁻¹' eligible) +
      rootExperiment (rootObservation post ⁻¹' projectedEdgeStrip parent
        (25 * octadicScale j + (Certificate.rho : ℝ))) := by
  dsimp only
  intro near
  let D := horizontalRoot (graft p positive sites)
  let post := fluidStage p positive sites (n+1)
  let parent := (sites n).placement
  let t := octadicScale parent.exponent
  let r := (Certificate.rho : ℝ) * t
  have hDO : IsOpen D := by
    rw [show D = ⋃ m, fluidStage p positive sites m from (fluidStage_union _ _ _).symm]
    exact isOpen_iUnion (fluidStage_open p positive sites)
  have hS : post ⊆ D := by
    rw [show D = ⋃ m, fluidStage p positive sites m from (fluidStage_union _ _ _).symm]
    exact subset_iUnion (fluidStage p positive sites) (n+1)
  have hBelow : ∀ y ∈ D, -(1/10 : ℝ) ≤ y.ofLp 2 :=
    horizontalRoot_bounded_below (graft_subset_horizontalPyramid p positive sites inside)
  have ht : 0 < t := octadicScale_pos _
  have hr : 0 < r := mul_pos (by norm_num [Certificate.rho]) ht
  have hscale : 20 * (Certificate.eps : ℝ) * (Certificate.tau : ℝ) * t ≤ (r/2)*octadicScale 24 := by
    have hc : 20 * (Certificate.eps : ℝ) * (Certificate.tau : ℝ) ≤
        ((Certificate.rho : ℝ)/2)*octadicScale 24 := by
      norm_num [Certificate.eps, Certificate.tau, Certificate.delta, Certificate.rho, octadicScale]
    calc
      _ ≤ (((Certificate.rho : ℝ)/2)*octadicScale 24)*t :=
        mul_le_mul_of_nonneg_right hc ht.le
      _ = _ := by dsimp [r]; ring
  let incoming := rootObservation post ⁻¹' eligible
  let failed := incoming ∩ (rootStageContinuation post ⁻¹' coneExcursion D r)
  let nearEdge := rootObservation post ⁻¹' projectedEdgeStrip parent
    (25 * octadicScale j + (Certificate.rho : ℝ))
  let lag := (rootObservation D ⁻¹' lateChildWindows h parent j) ∩ incoming
  have charge : rootExperiment failed ≤ ENNReal.ofReal (Certificate.theta : ℝ) *
      rootExperiment incoming :=
    root_cone_excursion_charge hDO (fluidStage_open p positive sites (n+1))
      (fun y hy => hBelow y (hS hy)) hE hr
      (fun x hx => nearTranslatedCone_window hr hscale (near x hx))
  have cover : lag ≤ᵐ[rootExperiment] failed ∪ nearEdge := by
    filter_upwards [rootExit_finite hDO hBelow] with w hw wlag
    by_cases hbad : rootStageContinuation post w ∈ coneExcursion D r
    · exact Or.inl ⟨wlag.2, hbad⟩
    · right
      obtain ⟨i, q, hq, hqj, hwin⟩ := wlag.1
      obtain ⟨y, hy, hyTube⟩ :=
        root_late_child_post_site_edge hDO hS hw hbad h i hq (by omega) hqj parent hwin
      apply markedEdgeTube_subset_projected h parent
      apply mem_iUnion.mpr
      refine ⟨i, mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr ?_⟩⟩
      simpa only [add_mul] using hyTube
  exact (measure_mono_ae cover).trans ((measure_union_le _ _).trans (add_le_add_left charge _))

end ABG4.PhysicalAge
