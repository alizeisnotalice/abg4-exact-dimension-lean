module

public import ABG4.PhysicalStage
public import ABG4.HomogeneousBlocks
public import Harmonic.VaryingDomains
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

namespace ABG4
open Filter Harmonic MeasureTheory ProbabilityTheory Set SixFaces
open scoped ENNReal Topology

theorem isCompact_rootFootprint : IsCompact rootFootprint := by
  have h : IsCompact (Set.univ.pi (fun _ : Fin 2 => Icc (-(1/2:ℝ)) (1/2))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  convert h.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨x.ofLp, hx, WithLp.toLp_ofLp _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

private theorem planeEmbed_mem_openFootprintWindow_imp {x : Ambient 2}
    (hx : planeEmbed x ∈ openFootprintWindow) : x ∈ rootFootprint := by
  intro j _
  apply abs_le.mp
  have hcoord : (planeEmbed x).ofLp j.castSucc = x.ofLp j := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 j.castSucc = x.ofLp j
    exact Fin.snoc_castSucc _ _ _
  have h := hx j
  rw [hcoord] at h
  exact h.le

private theorem planeEmbed_outside_horizontalRoot {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) {x : Ambient 2} (hx : x ∉ rootFootprint) :
    planeEmbed x ∉ horizontalRoot G := by
  have hz : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  rintro (h | h)
  · change 0 < (planeEmbed x).ofLp 2 at h
    simp only [hz, lt_self_iff_false] at h
  · apply hx
    apply planeEmbed_mem_openFootprintWindow_imp
    intro j
    have hj := hG h j
    rw [hz, abs_zero] at hj
    linarith

private theorem harmonicMeasure_domain_zero {D : Set (Ambient 3)} (hD : IsOpen D)
    (p : Ambient 3) : harmonicMeasure D p D = 0 := by
  by_cases hp : p ∈ D
  · apply measure_mono_null _ (harmonicMeasure_frontier_compl hD hp)
    intro x hx hfront
    exact hfront.2 (hD.interior_eq.symm ▸ hx)
  · rw [harmonicMeasure_of_notMem hD hp, Measure.dirac_apply' _ hD.measurableSet,
      indicator_of_notMem hp]

/-- On a measurable test inside the fixed horizontal window, the actual
finite root observation agrees with planar entrance flux. -/
theorem horizontalRootMeasure_apply_eq_planarEntranceMeasure
    {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G))
    {A : Set (Ambient 3)} (hA : MeasurableSet A) (hWin : A ⊆ openFootprintWindow) :
    horizontalRootMeasure G A = planarEntranceMeasure hU A := by
  have hPatch : MeasurableSet (A ∩ horizontalRootPatch G) :=
    hA.inter (measurable_horizontalRootPatch hU)
  rw [horizontalRootMeasure, Measure.restrict_apply hA,
    Measure.map_apply (measurable_rootObservation hU) hPatch,
    rootObservation_marginal hU (horizontalRoot_bounded_below hG) hPatch,
    planarEntranceMeasure_apply hU hA]
  have hEq (x : Ambient 2) :
      harmonicMeasure (horizontalRoot G) (planeEmbed x) (A ∩ horizontalRootPatch G) =
        harmonicMeasure (horizontalRoot G) (planeEmbed x) A := by
    have heq : A ∩ horizontalRootPatch G = A ∩ (horizontalRoot G)ᶜ := by
      ext y
      exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, hWin hy.1, hy.2⟩⟩
    rw [heq]
    exact measure_inter_conull (by
      simpa only [compl_compl] using (harmonicMeasure_domain_zero hU (planeEmbed x)))
  simp_rw [hEq]
  symm
  exact root_entrance_localization volume planeEmbed rootFootprint measurableSet_rootFootprint
    (horizontalRoot G) hU A hA fun x hx =>
      ⟨planeEmbed_outside_horizontalRoot hG hx,
        fun hy => hx (planeEmbed_mem_openFootprintWindow_imp (hWin hy))⟩

theorem horizontalRootMeasure_univ_eq_planarEntranceMeasure
    {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    horizontalRootMeasure G univ = planarEntranceMeasure hU openFootprintWindow := by
  rw [← horizontalRootMeasure_apply_eq_planarEntranceMeasure hG hU
    isOpen_openFootprintWindow.measurableSet subset_rfl]
  simp only [horizontalRootMeasure, Measure.restrict_apply, MeasurableSet.univ,
    isOpen_openFootprintWindow.measurableSet, univ_inter, horizontalRootPatch, ← inter_assoc, inter_self]

private theorem exists_scalarWiener_safe_time :
    ∃ t : Time, t ≠ 0 ∧
      0 < wienerMeasure {path : Path ℝ | (t : ℝ≥0∞) < exitTime (Ioo (-(1/4:ℝ)) (1/4)) path} := by
  let time (n : ℕ) : Time := 1 / ((n : Time) + 1)
  let safe (n : ℕ) : Set (Path ℝ) :=
    {path | (time n : ℝ≥0∞) < exitTime (Ioo (-(1/4:ℝ)) (1/4)) path}
  have hCover : ∀ᵐ path ∂wienerMeasure, path ∈ ⋃ n, safe n := by
    have hStart := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at hStart
    filter_upwards [hStart.ae_eq_of_dirac] with path hPath
    obtain ⟨ε, hε, hCont⟩ := Metric.continuousAt_iff.mp (path.continuous.continuousAt (x := 0))
      (1/4 : ℝ) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change (time n : ℝ≥0∞) < exitTime (Ioo (-(1/4:ℝ)) (1/4)) path
    apply lt_of_not_ge
    intro hExit
    obtain ⟨t, ht, hOut⟩ := (exitTime_le_iff_exists isOpen_Ioo path (time n)).mp hExit
    apply hOut
    have hTime : (time n : ℝ) < ε := by
      simpa only [time, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using hn
    have hDist : dist t 0 < ε := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
      exact (show (t : ℝ) ≤ (time n : ℝ) from ht).trans_lt hTime
    have hNear := hCont hDist
    change path 0 = 0 at hPath
    rw [hPath, Real.dist_eq, sub_zero] at hNear
    exact abs_lt.mp hNear
  by_contra! hZero
  have hNull : wienerMeasure (⋃ n, safe n) = 0 := by
    apply measure_iUnion_null_iff.mpr
    intro n
    apply le_antisymm _ bot_le
    exact hZero (time n) (by dsimp only [time]; positivity)
  have hAvoid : ∀ᵐ path ∂wienerMeasure, path ∉ ⋃ n, safe n := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hNull
  have hBoth : ∀ᵐ _ ∂wienerMeasure, False := by
    filter_upwards [hCover, hAvoid] with path h hp
    exact hp h
  have hZeroMeasure : wienerMeasure = 0 := by simpa using hBoth
  have hUniv := measure_univ (μ := wienerMeasure)
  rw [hZeroMeasure] at hUniv
  simp at hUniv

/-- The root aperture has strictly positive mass. At a fixed positive time,
the independent vertical coordinate has a positive Gaussian chance of reaching
below the slab, while both tangential coordinates stay in the aperture. -/
theorem horizontalRootMeasure_univ_pos
    {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    0 < horizontalRootMeasure G univ := by
  obtain ⟨t, ht, hs⟩ := exists_scalarWiener_safe_time
  let safe : Set (Path ℝ) :=
    {path | (t : ℝ≥0∞) < exitTime (Ioo (-(1/4:ℝ)) (1/4)) path}
  let down : Set (Path ℝ) := {path | path t ∈ Iic (-(1:ℝ))}
  let C (i : Fin 3) : Set (Path ℝ) := if i = 2 then down else safe
  have hSafe : MeasurableSet safe := by
    simpa only [safe, compl_ofPred, not_le] using
      (isClosed_exitTime_le (isOpen_Ioo (a := -(1/4:ℝ)) (b := 1/4)) t).measurableSet.compl
  have hDown : MeasurableSet down := (ContinuousMap.measurable_eval t) measurableSet_Iic
  have hDownPos : 0 < wienerMeasure down := by
    have hEval := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t
    change 0 < wienerMeasure ((fun path : Path ℝ => path t) ⁻¹' Iic (-(1:ℝ)))
    rw [← Measure.map_apply (ContinuousMap.measurable_eval t) measurableSet_Iic, hEval.map_eq]
    apply pos_of_ne_zero
    intro h
    have hVol := gaussianReal_absolutelyContinuous' 0 ht h
    rw [Real.volume_Iic] at hVol
    exact ENNReal.top_ne_zero hVol
  have hProd : 0 < coordinateWiener 3 (Set.univ.pi C) := by
    rw [coordinateWiener_eq_pi, Measure.pi_pi]
    apply pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      by_cases hi : i = 2
      · simpa only [C, hi, ite_true] using hDownPos.ne'
      · simpa only [C, hi, ite_false] using hs.ne'
  let p := facetShift
  have hp : p ∈ upperHalfSpace 2 := by
    change (0:ℝ) < if (2 : Fin 3) = 2 then 1/2 else 0
    norm_num
  have hLower := horizontalRoot_bounded_below hG
  have hPos : 0 < harmonicMeasure (horizontalRoot G) p openFootprintWindow := by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _
        (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound p 2 hLower),
      Measure.map_apply (measurable_exitPoint hU) isOpen_openFootprintWindow.measurableSet,
      euclideanWiener_eq_map, Measure.map_apply (measurable_assemblePaths p)
        (isOpen_openFootprintWindow.measurableSet.preimage (measurable_exitPoint hU))]
    apply hProd.trans_le (measure_mono ?_)
    intro a ha
    let w := assemblePaths p a
    have hAtLast : (w t).ofLp 2 < -(1/10:ℝ) := by
      have haLast : a 2 t ≤ -(1:ℝ) := by
        simpa [C, down] using ha (2 : Fin 3) (mem_univ _)
      rw [assemblePaths_coordinate]
      have hp2 : p.ofLp 2 = (1/2:ℝ) := by simp [p, facetShift]
      linarith
    have hOut : w t ∉ horizontalRoot G := fun h => (not_lt_of_ge (hLower _ h)) hAtLast
    have hExit : exitTime (horizontalRoot G) w ≤ (t : ℝ≥0∞) :=
      (exitTime_le_iff_exists hU w t).mpr ⟨t, le_rfl, hOut⟩
    have hExitTime : (exitTime (horizontalRoot G) w).toNNReal ≤ t :=
      ENNReal.toNNReal_mono ENNReal.coe_ne_top hExit
    change exitPoint (horizontalRoot G) w ∈ openFootprintWindow
    intro j
    have hj : j.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last j
    have haSafe : (t : ℝ≥0∞) < exitTime (Ioo (-(1/4:ℝ)) (1/4)) (a j.castSucc) := by
      simpa [C, hj, safe] using ha j.castSucc (mem_univ _)
    have hAt : a j.castSucc ((exitTime (horizontalRoot G) w).toNNReal) ∈ Ioo (-(1/4:ℝ)) (1/4) := by
      by_contra h
      exact haSafe.not_ge ((exitTime_le_iff_exists isOpen_Ioo _ t).mpr ⟨_, hExitTime, h⟩)
    change |(w ((exitTime (horizontalRoot G) w).toNNReal)).ofLp j.castSucc| < 1/2
    rw [assemblePaths_coordinate]
    have hpCoord : p.ofLp j.castSucc = 0 := by simp [p, facetShift, hj]
    rw [hpCoord, zero_add]
    exact (abs_lt.mpr hAt).trans (by norm_num)
  rw [horizontalRootMeasure_univ_eq_planarEntranceMeasure hG hU,
    planarEntranceMeasure_apply hU isOpen_openFootprintWindow.measurableSet]
  apply pos_of_ne_zero
  exact fun h => hPos.ne' ((harmonicMeasure_null_iff_planar_entrance hU subset_union_left hLower p hp
    isOpen_openFootprintWindow.measurableSet).mpr h)

private theorem footprintWall_coordinates {x : Ambient 3}
    (hx : x ∈ frontier openFootprintWindow) :
    ∃ j : Fin 2, |x.ofLp j.castSucc| = 1/2 := by
  have hBound (j : Fin 2) : |x.ofLp j.castSucc| ≤ 1/2 := by
    have hClosed : IsClosed {y : Ambient 3 | |y.ofLp j.castSucc| ≤ 1/2} :=
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs continuous_const
    have hSub : openFootprintWindow ⊆ {y : Ambient 3 | |y.ofLp j.castSucc| ≤ 1/2} :=
      fun y hy => (show |y.ofLp j.castSucc| < 1/2 from hy j).le
    exact (hClosed.closure_subset_iff.mpr hSub) hx.1
  by_contra! hn
  apply hx.2
  rw [isOpen_openFootprintWindow.interior_eq]
  exact fun j => lt_of_le_of_ne (hBound j) (hn j)

private theorem rootWall_height_zero {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) {x : Ambient 3} (hx : x ∈ frontier (horizontalRoot G))
    {j : Fin 2} (hWall : |x.ofLp j.castSucc| = 1/2) : x.ofLp 2 = 0 := by
  let up := {y : Ambient 3 | 0 ≤ y.ofLp 2}
  let pyr := {y : Ambient 3 | |y.ofLp 2| ≤ (1/5)*(1/2-|y.ofLp j.castSucc|)}
  have hz : x.ofLp 2 ≤ 0 := le_of_not_gt (fun h => hx.2 (hU.interior_eq.symm ▸ Or.inl h))
  have hc : IsClosed (up ∪ pyr) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).union
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs
        (continuous_const.mul (continuous_const.sub
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs)))
  have hSub : horizontalRoot G ⊆ up ∪ pyr := by
    rintro y (hy | hy)
    · exact Or.inl (show (0:ℝ) < y.ofLp 2 from hy).le
    · exact Or.inr (hG hy j).le
  rcases hc.closure_subset_iff.mpr hSub hx.1 with hy | hy
  · exact le_antisymm hz hy
  · change |x.ofLp 2| ≤ (1/5)*(1/2-|x.ofLp j.castSucc|) at hy
    rw [hWall, sub_self, mul_zero] at hy
    exact abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))

/-- On the exit surface, the boundary of the fixed aperture window lies
in four affine lines. Centered Brownian paths avoid the corresponding cube
edges after translating the pole back to the origin. -/
theorem planarEntranceMeasure_frontier_openFootprintWindow_zero
    {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    planarEntranceMeasure hU (frontier openFootprintWindow) = 0 := by
  let p := facetShift
  have hp : p ∈ upperHalfSpace 2 := by
    change (0:ℝ) < if (2 : Fin 3) = 2 then 1/2 else 0
    norm_num
  have hLower := horizontalRoot_bounded_below hG
  let U := horizontalRoot G
  let A := frontier openFootprintWindow ∩ frontier U
  have hA : MeasurableSet A := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  have hSupport := harmonicMeasure_frontier_compl hU (show p ∈ U from Or.inl hp)
  rw [planarEntranceMeasure_apply hU isClosed_frontier.measurableSet,
    ← harmonicMeasure_null_iff_planar_entrance hU subset_union_left hLower p hp
      isClosed_frontier.measurableSet, ← measure_inter_conull (s := frontier openFootprintWindow) hSupport]
  change harmonicMeasure U p A = 0
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _
      (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound p 2 hLower),
    Measure.map_apply (measurable_exitPoint hU) hA, ← map_translatePath_euclideanWiener p]
  have hTranslate : Measurable (translatePath p) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hTranslate (hA.preimage (measurable_exitPoint hU))]
  apply measure_mono_null _ (ae_iff.mp center_avoids_edges)
  intro w hw hAvoid
  let w' := translatePath p w
  let t := (exitTime U w').toNNReal
  have hx : exitPoint U w' ∈ A := hw
  obtain ⟨j, hj⟩ := footprintWall_coordinates hx.1
  have hZero := rootWall_height_zero hG hU hx.2 hj
  have hNe : j.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last j
  have hCoord : p.ofLp j.castSucc = 0 := by simp [p, facetShift, hNe]
  have hLast : p.ofLp 2 = (1/2:ℝ) := by simp [p, facetShift]
  have hAction : exitPoint U w' = p + w t := translatePath_apply p w t
  rw [hAction] at hj hZero
  change |p.ofLp j.castSucc + (w t).ofLp j.castSucc| = 1/2 at hj
  change p.ofLp 2 + (w t).ofLp 2 = 0 at hZero
  rw [hCoord, zero_add] at hj
  rw [hLast] at hZero
  have hz : |(w t).ofLp 2| = (1/2:ℝ) := by
    rw [show (w t).ofLp 2 = -(1/2:ℝ) by linarith]
    norm_num
  exact hAvoid t (mem_edgeLines_of_two_abs hNe hj hz)

/-- The conditional law on the root aperture, extended by zero if that
aperture has zero mass. -/
noncomputable def normalizedHorizontalRootMeasure (G : Set (Ambient 3)) :
    Measure (Ambient 3) :=
  (horizontalRootMeasure G univ)⁻¹ • horizontalRootMeasure G

theorem normalizedHorizontalRootMeasure_isProbabilityMeasure {G : Set (Ambient 3)}
    (h : 0 < horizontalRootMeasure G univ) :
    IsProbabilityMeasure (normalizedHorizontalRootMeasure G) := by
  constructor
  rw [normalizedHorizontalRootMeasure, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)]

theorem normalizedHorizontalRootMeasure_real_eq_div (G : Set (Ambient 3))
    (A : Set (Ambient 3)) :
    (normalizedHorizontalRootMeasure G).real A =
      (horizontalRootMeasure G).real A / (horizontalRootMeasure G).real univ := by
  rw [normalizedHorizontalRootMeasure, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- The actual normalized word mass is the ratio of two planar-flux tests
with the same fixed horizontal window. -/
theorem normalizedHorizontalRootMeasure_map_real_word
    {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G))
    {label : Ambient 3 → W} (hLabel : Measurable label) (w : W) :
    ((normalizedHorizontalRootMeasure G).map label).real {w} =
      (planarEntranceMeasure hU).real (label ⁻¹' {w} ∩ openFootprintWindow) /
        (planarEntranceMeasure hU).real openFootprintWindow := by
  rw [map_measureReal_apply hLabel (measurableSet_singleton w),
    normalizedHorizontalRootMeasure_real_eq_div]
  simp only [measureReal_def]
  congr 1
  · rw [← horizontalRootMeasure_apply_eq_planarEntranceMeasure hG hU
      ((hLabel (measurableSet_singleton w)).inter isOpen_openFootprintWindow.measurableSet)
      inter_subset_right]
    simp only [horizontalRootMeasure, Measure.restrict_apply, hLabel (measurableSet_singleton w),
      MeasurableSet.inter, isOpen_openFootprintWindow.measurableSet]
    congr 2
    ext y
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [horizontalRootMeasure_univ_eq_planarEntranceMeasure hG hU]

private theorem compactSideConvergence_const {n : ℕ} (A : Set (Ambient n)) :
    CompactSideConvergence (fun _ => A) A :=
  ⟨fun _ _ h => Eventually.of_forall fun _ => h.trans interior_subset,
    fun _ _ h => Eventually.of_forall fun _ => h⟩

/-- Fixed continuity-cell tests and a null footprint wall give convergence
of every normalized physical word probability. -/
theorem tendsto_normalizedHorizontalRootMeasure_map_real_word
    {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {grafts : ℕ → Set (Ambient 3)} {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hGrafts : ∀ j, grafts j ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (hOpen : ∀ j, IsOpen (horizontalRoot (grafts j)))
    (hSide : CompactSideConvergence (fun j => horizontalRoot (grafts j)) (horizontalRoot G))
    (hCorks : HasExteriorCorkscrews (horizontalRoot G))
    {label : Ambient 3 → W} (hLabel : Measurable label) (w : W)
    (hNullWord : planarEntranceMeasure hU (frontier (label ⁻¹' {w} ∩ openFootprintWindow)) = 0) :
    Tendsto (fun j => ((normalizedHorizontalRootMeasure (grafts j)).map label).real {w})
      atTop (𝓝 (((normalizedHorizontalRootMeasure G).map label).real {w})) := by
  have converge (A : Set (Ambient 3)) (hA : MeasurableSet A) (hWin : A ⊆ openFootprintWindow)
      (hNullA : planarEntranceMeasure hU (frontier A) = 0) :
      Tendsto (fun j => (planarEntranceMeasure (hOpen j)).real A) atTop
        (𝓝 ((planarEntranceMeasure hU).real A)) :=
    tendsto_planarEntranceMeasure_real_varyingPatches hOpen hU hSide hCorks
      (horizontalRoot_bounded_below hG) (fun j => horizontalRoot_bounded_below (hGrafts j))
      isCompact_rootFootprint (fun _ hx => planeEmbed_outside_horizontalRoot hG hx)
      (fun j _ hx => planeEmbed_outside_horizontalRoot (hGrafts j) hx)
      (fun _ => hA) hA (compactSideConvergence_const A)
      (fun _ hx h => hx (planeEmbed_mem_openFootprintWindow_imp (hWin h)))
      (fun _ _ hx h => hx (planeEmbed_mem_openFootprintWindow_imp (hWin h))) hNullA
  have hWord := converge (label ⁻¹' {w} ∩ openFootprintWindow)
    ((hLabel (measurableSet_singleton w)).inter isOpen_openFootprintWindow.measurableSet)
    inter_subset_right hNullWord
  have hWindow := converge openFootprintWindow isOpen_openFootprintWindow.measurableSet
    subset_rfl (planarEntranceMeasure_frontier_openFootprintWindow_zero hG hU)
  have hDen : (planarEntranceMeasure hU).real openFootprintWindow ≠ 0 := by
    rw [measureReal_def, ← horizontalRootMeasure_univ_eq_planarEntranceMeasure hG hU]
    exact (ENNReal.toReal_pos (horizontalRootMeasure_univ_pos hG hU).ne' (measure_ne_top _ _)).ne'
  simp_rw [normalizedHorizontalRootMeasure_map_real_word (hGrafts _) (hOpen _) hLabel w,
    normalizedHorizontalRootMeasure_map_real_word hG hU hLabel w]
  exact hWord.div hWindow hDen

/-- Convergence along every sequence with growing initial runs is uniform
over all schedules with sufficiently long initial runs. -/
theorem eventually_uniform_of_tendsto_along_long_runs {Future : Type*}
    (runLength : Future → ℕ) (mass : Future → ℝ) (limit : ℝ)
    (hSeq : ∀ future : ℕ → Future, Tendsto (runLength ∘ future) atTop atTop →
      Tendsto (mass ∘ future) atTop (𝓝 limit)) :
    ∀ δ > 0, ∃ m, ∀ future, m ≤ runLength future → |mass future - limit| < δ := by
  classical
  intro δ hδ
  by_contra! hBad
  choose future hRun hError using hBad
  have hRun' : Tendsto (runLength ∘ future) atTop atTop :=
    tendsto_atTop_mono hRun tendsto_id
  have hGood := (Metric.tendsto_nhds.mp (hSeq future hRun') δ hδ)
  obtain ⟨n, hn⟩ := hGood.exists
  exact (not_lt_of_ge (hError n)) (by simpa only [Function.comp_apply, Real.dist_eq] using hn)

theorem tendsto_normalizedHorizontalRootMeasure_map_real_word_of_long_runs
    {Future W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    (runLength : Future → ℕ) {graftFor : Future → Set (Ambient 3)} {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hGrafts : ∀ future, graftFor future ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (hOpen : ∀ future, IsOpen (horizontalRoot (graftFor future)))
    (hSide : ∀ future : ℕ → Future, Tendsto (runLength ∘ future) atTop atTop →
      CompactSideConvergence (fun j => horizontalRoot (graftFor (future j))) (horizontalRoot G))
    (hCorks : HasExteriorCorkscrews (horizontalRoot G))
    {label : Ambient 3 → W} (hLabel : Measurable label) (w : W)
    (hNullWord : planarEntranceMeasure hU (frontier (label ⁻¹' {w} ∩ openFootprintWindow)) = 0) :
    Tendsto (fun future => ((normalizedHorizontalRootMeasure (graftFor future)).map label).real {w})
      (comap runLength atTop) (𝓝 (((normalizedHorizontalRootMeasure G).map label).real {w})) := by
  apply tendsto_word_mass_of_long_runs runLength _ _
  apply eventually_uniform_of_tendsto_along_long_runs runLength _ _
  intro future hRun
  exact tendsto_normalizedHorizontalRootMeasure_map_real_word hG
    (fun j => hGrafts (future j)) hU (fun j => hOpen (future j)) (hSide future hRun)
    hCorks hLabel w hNullWord


/-- Shared open stages give compact interior containment. A closed
thickening bound for the rest of the schedule gives compact exterior containment. -/
theorem compactSideConvergence_of_shared_stages
    {n : ℕ} {domains stages : ℕ → Set (Ambient n)} {D : Set (Ambient n)}
    (hStage : ∀ m, IsOpen (stages m)) (hMonotone : Monotone stages)
    (hUnion : (⋃ m, stages m) = D)
    (hShare : ∀ m, ∀ᶠ j in atTop, stages m ⊆ domains j)
    (hOuter : ∀ ε > 0, ∀ᶠ j in atTop, domains j ⊆ Metric.cthickening ε D) :
    CompactSideConvergence domains D := by
  constructor
  · intro K hK hInt
    have hCover : K ⊆ ⋃ m, stages m := by
      rw [hUnion]
      exact hInt.trans interior_subset
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover stages hStage hCover
    apply (hShare (t.sup id)).mono
    intro j hInside x hx
    obtain ⟨m, hm, hxStage⟩ := mem_iUnion₂.mp (ht hx)
    exact hInside (hMonotone (Finset.le_sup (f := id) hm) hxStage)
  · intro K hK hExt
    have hD : Disjoint K (closure D) := disjoint_left.mpr fun _ hx => hExt hx
    obtain ⟨ε, hε, hDisjoint⟩ := hD.exists_cthickenings hK isClosed_closure
    filter_upwards [hOuter ε hε] with j hj
    have hClosure : closure (domains j) ⊆ Metric.cthickening ε (closure D) := by
      rw [Metric.cthickening_closure]
      exact Metric.isClosed_cthickening.closure_subset_iff.mpr hj
    intro x hx hx'
    exact disjoint_left.mp hDisjoint (Metric.self_subset_cthickening K hx) (hClosure hx')

/-- Stages with the same physical cap sequence agree through the last
shared cap. This permits the install order and placements to be checked
at the level of caps. -/
theorem physical_fluidStage_eq_of_shared_caps
    {p q : ℝ} {positive negative : PhysicalStage.CapProfile}
    {sites other : ℕ → PhysicalStage.Site} {m : ℕ}
    (hShare : ∀ i < m, PhysicalStage.siteCap p positive (sites i) =
      PhysicalStage.siteCap q negative (other i)) :
    PhysicalStage.fluidStage p positive sites m = PhysicalStage.fluidStage q negative other m := by
  induction m with
  | zero => rw [PhysicalStage.fluidStage_zero, PhysicalStage.fluidStage_zero]
  | succ m ih =>
    rw [PhysicalStage.fluidStage_succ, PhysicalStage.fluidStage_succ,
      ih (fun i hi => hShare i (hi.trans (Nat.lt_succ_self m))), hShare m (Nat.lt_succ_self m)]

private theorem norm_le_one_of_mem_horizontalPyramid {x : Ambient 3}
    (hx : x ∈ horizontalPyramid) : ‖x‖ ≤ 1 := by
  have hTangential (j : Fin 2) : |x.ofLp j.castSucc| ≤ 1/2 := by
    have hj := hx j
    linarith [abs_nonneg (x.ofLp 2)]
  have hVertical : |x.ofLp 2| ≤ 1/10 := by
    have h := hx 0
    linarith [abs_nonneg (x.ofLp (0 : Fin 2).castSucc)]
  have hsquare (a b : ℝ) (h : |a| ≤ b) : a^2 ≤ b^2 := by
    have hh := mul_le_mul h h (abs_nonneg a) ((abs_nonneg a).trans h)
    rw [← pow_two, sq_abs, ← pow_two] at hh
    exact hh
  have h0 : (x.ofLp (0 : Fin 3)) ^ 2 ≤ (1/2:ℝ)^2 :=
    hsquare _ _ (hTangential 0)
  have h1 : (x.ofLp (1 : Fin 3)) ^ 2 ≤ (1/2:ℝ)^2 :=
    hsquare _ _ (hTangential 1)
  have h2 : (x.ofLp 2) ^ 2 ≤ (1/10:ℝ)^2 := hsquare _ _ hVertical
  have hNorm : ‖x‖ ^ 2 ≤ (1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith
  nlinarith [norm_nonneg x]

/-- A scaled installation window has diameter at most twice its octadic scale. -/
theorem physical_dist_le_of_mem_siteWindow (s : PhysicalStage.Site)
    {x y : Ambient 3} (hx : x ∈ PhysicalStage.siteWindow s)
    (hy : y ∈ PhysicalStage.siteWindow s) :
    dist x y ≤ 2 * PhysicalStage.octadicScale s.placement.exponent := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  change dist (s.placement.place u) (s.placement.place v) ≤ _
  rw [PhysicalStage.OctadicPlacement.dist_place, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (PhysicalStage.octadicScale_pos _).le
  have hu' := norm_le_one_of_mem_horizontalPyramid hu
  have hv' := norm_le_one_of_mem_horizontalPyramid hv
  have h := dist_triangle u 0 v
  rw [dist_zero_right, dist_zero_left] at h
  linarith

/-- A point in a small physical window anchored in the homogeneous domain
is close to that domain. In applications the anchor can lie in the
old fluid of a shared ancestor. -/
theorem physical_mem_cthickening_of_shared_window (s : PhysicalStage.Site)
    {D : Set (Ambient 3)} {x y : Ambient 3} {ε : ℝ}
    (hx : x ∈ PhysicalStage.siteWindow s)
    (hy : y ∈ PhysicalStage.siteOldFluid s) (hD : y ∈ D)
    (hScale : 2 * PhysicalStage.octadicScale s.placement.exponent ≤ ε) :
    x ∈ Metric.cthickening ε D := by
  have hyWindow : y ∈ PhysicalStage.siteWindow s := by
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv.1, rfl⟩
  exact Metric.mem_cthickening_of_dist_le x y ε D hD
    ((physical_dist_le_of_mem_siteWindow s hx hyWindow).trans hScale)

/-- For a family of long-run root domains, common installed caps and
small anchored windows covering the remaining fluid imply compact-side
convergence to the homogeneous root. -/
theorem compactSideConvergence_physical_of_shared_caps_and_windows
    {Future : Type*} (runLength : Future → ℕ)
    (p : ℝ) (positive : PhysicalStage.CapProfile) (sites : ℕ → PhysicalStage.Site)
    (pFor : Future → ℝ) (profileFor : Future → PhysicalStage.CapProfile)
    (sitesFor : Future → ℕ → PhysicalStage.Site)
    (hShare : ∀ m, ∃ M, ∀ future, M ≤ runLength future →
      ∀ i < m, PhysicalStage.siteCap p positive (sites i) =
        PhysicalStage.siteCap (pFor future) (profileFor future) (sitesFor future i))
    (hTail : ∀ ε > 0, ∃ M, ∀ future, M ≤ runLength future →
      ∀ x ∈ horizontalRoot (PhysicalStage.graft (pFor future) (profileFor future) (sitesFor future)),
        x ∉ horizontalRoot (PhysicalStage.graft p positive sites) →
        ∃ s : PhysicalStage.Site, x ∈ PhysicalStage.siteWindow s ∧
          (∃ y ∈ PhysicalStage.siteOldFluid s, y ∈ horizontalRoot (PhysicalStage.graft p positive sites)) ∧
          2 * PhysicalStage.octadicScale s.placement.exponent ≤ ε)
    (future : ℕ → Future) (hRun : Tendsto (runLength ∘ future) atTop atTop) :
    CompactSideConvergence
      (fun j => horizontalRoot (PhysicalStage.graft (pFor (future j))
        (profileFor (future j)) (sitesFor (future j))))
      (horizontalRoot (PhysicalStage.graft p positive sites)) := by
  apply compactSideConvergence_of_shared_stages
    (PhysicalStage.fluidStage_open p positive sites)
    (PhysicalStage.fluidStage_monotone p positive sites)
    (PhysicalStage.fluidStage_union p positive sites)
  · intro m
    obtain ⟨M, hM⟩ := hShare m
    filter_upwards [hRun.eventually_ge_atTop M] with j hj
    rw [physical_fluidStage_eq_of_shared_caps (hM (future j) hj),
      ← PhysicalStage.fluidStage_union]
    exact subset_iUnion _ m
  · intro ε hε
    obtain ⟨M, hM⟩ := hTail ε hε
    filter_upwards [hRun.eventually_ge_atTop M] with j hj x hx
    by_cases hD : x ∈ horizontalRoot (PhysicalStage.graft p positive sites)
    · exact Metric.self_subset_cthickening _ hD
    · obtain ⟨s, hs, ⟨y, hy, hyD⟩, hScale⟩ := hM (future j) hj x hx hD
      exact physical_mem_cthickening_of_shared_window s hs hy hyD hScale

end ABG4
