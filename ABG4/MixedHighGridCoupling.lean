module

public import ABG4.MixedPhaseGeometryIntegration
public import ABG4.PhysicalAge
public import ABG4.PhysicalRootContinuity
public import Harmonic.PlanarBalance
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section

namespace ABG4.MixedHighGridCoupling

open Filter Harmonic MeasureTheory Metric MixedPhaseGeometry OrganizedSites PhysicalMixedLayout
open PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology symmDiff

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- The stage immediately before width 8⁻ᵐ, including the initial unmodified plane. -/
def preGridStage (B : GeneratorBounds t) : ℕ → Set (Ambient 3)
  | 0 => stage B 1 0
  | n+1 => stage B 1 (cutoff t 1 n)

/-- The coarser terminal grid spacing, exactly 8^(-m + floor √m). -/
def gridTransferScale (m : ℕ) : ℝ := octadicScale (m - m.sqrt)

private theorem preGridStage_open (B : GeneratorBounds t) (m : ℕ) :
    IsOpen (preGridStage B m) := by
  cases m <;> exact fluidStage_open 1 (positiveProfile B) (tree t 1).site _

private theorem preGridStage_upper (B : GeneratorBounds t) (m : ℕ) :
    upperHalfSpace 2 ⊆ preGridStage B m := by
  cases m <;> exact subset_union_left

private theorem preGridStage_subset (B : GeneratorBounds t) (m : ℕ) :
    preGridStage B m ⊆ horizontalRoot (mixedGraft B 1) := by
  rw [eventualFluid_eq_union_stages]
  cases m with
  | zero => exact subset_iUnion (stage B 1) 0
  | succ m => exact subset_iUnion (stage B 1) (cutoff t 1 m)

/-- For both the original and coarse grid, the power of eight is exact. -/
theorem gridTransferScale_eq (m : ℕ) :
    gridTransferScale m = octadicScale m * (8:ℝ)^m.sqrt := by
  rw [gridTransferScale,octadicScale,octadicScale]
  have h : (8:ℝ)^m = 8^(m-m.sqrt)*8^m.sqrt := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.sqrt_le_self m)]
  rw [h,mul_inv_rev]
  field_simp

theorem gridTransferScale_pos (m : ℕ) : 0 < gridTransferScale m :=
  octadicScale_pos _

theorem gridTransferScale_tendsto : Tendsto gridTransferScale atTop (𝓝 0) := by
  have hIndex : Tendsto (fun m : ℕ => m-m.sqrt) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k), eventually_ge_atTop 4] with m hm h4
    have h₂ : 2 ≤ m.sqrt := Nat.le_sqrt.mpr h4
    have hMul := Nat.mul_le_mul_left m.sqrt h₂
    have h := hMul.trans (Nat.sqrt_le m)
    omega
  have h : Tendsto (fun k : ℕ => (8:ℝ)⁻¹^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change Tendsto (fun m : ℕ => ((8:ℝ)^(m-m.sqrt))⁻¹) atTop (𝓝 0)
  simpa only [inv_pow,Function.comp_def] using h.comp hIndex

private theorem finiteExit_nesting {U D : Set (Ambient 3)} (hD : IsOpen D)
    (hUD : U ⊆ D) (γ : Path (Ambient 3)) (hFin : exitTime D γ ≠ ⊤) :
    exitPoint D γ = exitPoint D
      (translatePath (exitPoint U γ) (futurePath (exitTime U γ).toNNReal γ)) := by
  let u := (exitTime U γ).toNNReal
  let v := (exitTime D γ).toNNReal
  have hUV := exitTime_mono_domain hUD γ
  have hUfin := ne_top_of_le_ne_top hFin hUV
  have huv : u ≤ v := ENNReal.toNNReal_mono hFin hUV
  let γ' := translatePath (exitPoint U γ) (futurePath u γ)
  have hShift (r : Time) : γ' r = γ (u+r) := by
    dsimp only [γ']
    rw [translatePath_apply, futurePath_apply]
    have he : exitPoint U γ = γ u := by unfold exitPoint u; rfl
    rw [he, add_comm (γ u), sub_add_cancel]
  have hExit (p : Path (Ambient 3)) (h : exitTime D p ≠ ⊤) : exitPoint D p ∉ D := by
    obtain ⟨s,hs,hs'⟩ := (exitTime_le_iff_exists hD p (exitTime D p).toNNReal).mp
      (ENNReal.coe_toNNReal h).ge
    have h' := (exitTime_le_iff_exists hD p s).mpr ⟨s,le_rfl,hs'⟩
    rw [← ENNReal.coe_toNNReal h, ENNReal.coe_le_coe] at h'
    change p (exitTime D p).toNNReal ∉ D
    rwa [← le_antisymm hs h']
  have hOutside : γ' (v-u) ∉ D := by
    rw [hShift,add_tsub_cancel_of_le huv]
    exact hExit γ hFin
  have hTime := (exitTime_le_iff_exists hD γ' (v-u)).mpr ⟨_,le_rfl,hOutside⟩
  have hFin' := ne_top_of_le_ne_top ENNReal.coe_ne_top hTime
  rw [← ENNReal.coe_toNNReal hFin', ENNReal.coe_le_coe] at hTime
  have hBack := (exitTime_le_iff_exists hD γ (u + (exitTime D γ').toNNReal)).mpr
    ⟨_,le_rfl, hShift _ ▸ hExit γ' hFin'⟩
  rw [← ENNReal.coe_toNNReal hFin, ENNReal.coe_le_coe,add_comm] at hBack
  change γ v = γ' (exitTime D γ').toNNReal
  rw [hShift,le_antisymm hTime (tsub_le_iff_right.mpr hBack),add_tsub_cancel_of_le huv]

private theorem rootExit_far_le {U D : Set (Ambient 3)} (hU : IsOpen U) (hD : IsOpen D)
    (hUD : U ⊆ D) (hUpper : upperHalfSpace 2 ⊆ U)
    (hLow : ∀ x ∈ D, -(1/10:ℝ) ≤ x.ofLp 2) {s : ℝ} {q : ℝ≥0∞}
    (hPoint : ∀ x ∈ frontier U, harmonicMeasure D x (closedBall x s)ᶜ ≤ q) :
    rootExperiment {w | s < dist (rootObservation D w) (rootObservation U w)} ≤ q := by
  let E : Set (Ambient 2 × Path (Ambient 3)) :=
    {w | s < dist (rootObservation D w) (rootObservation U w)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_rootObservation hD).dist (measurable_rootObservation hU))
  let Bad : Set (Ambient 3 × Path (Ambient 3)) :=
    {w | s < dist (exitPoint D (translatePath w.1 w.2)) w.1}
  have hBad : MeasurableSet Bad := measurableSet_lt measurable_const
    (((measurable_exitPoint hD).comp measurable_translatePath).dist measurable_fst)
  let hULow := fun x hx => hLow x (hUD hx)
  change rootExperiment E ≤ q
  have hConst : (∫⁻ _x, q ∂rootStartingLaw) = q := by rw [lintegral_const,measure_univ,mul_one]
  rw [rootExperiment, Measure.prod_apply hE, ← hConst]
  apply lintegral_mono
  intro x
  let pole := planeEmbed x
  let translate := translatePath pole
  have hTranslate : Measurable translate :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hDfin (y : Ambient 3) : ∀ᵐ γ ∂euclideanWiener 3 y, exitTime D γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit_of_lower_coordinate_bound y 2 hLow
  have hUfin : ∀ᵐ γ ∂euclideanWiener 3 pole, exitTime U γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit_of_lower_coordinate_bound pole 2 hULow
  let A : Set (Path (Ambient 3)) := {γ | s < dist (exitPoint D γ) (exitPoint U γ)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((measurable_exitPoint hD).dist (measurable_exitPoint hU))
  have hPre : Prod.mk x ⁻¹' E = translate ⁻¹' A := rfl
  change euclideanWiener 3 0 (Prod.mk x ⁻¹' E) ≤ q
  rw [hPre, ← Measure.map_apply hTranslate hA, map_translatePath_euclideanWiener]
  let obs (γ : Path (Ambient 3)) := (exitPoint U γ, futurePath (exitTime U γ).toNNReal γ)
  have hObs : Measurable obs := (measurable_exitPoint hU).prodMk
    (measurable_futurePath_stopped ((measurable_exitTime hU).ennreal_toNNReal))
  have hAE : A =ᵐ[euclideanWiener 3 pole] obs ⁻¹' Bad := by
    filter_upwards [hDfin pole] with γ hγ
    change (s < dist (exitPoint D γ) (exitPoint U γ)) ↔
      (s < dist (exitPoint D (translatePath (exitPoint U γ)
        (futurePath (exitTime U γ).toNNReal γ))) (exitPoint U γ))
    rw [← finiteExit_nesting hD hUD γ hγ]
  rw [measure_congr hAE, ← Measure.map_apply hObs hBad,
    joint_exit_and_future_of_ae_finite pole hU hUfin, Measure.prod_apply hBad]
  have hFront : ∀ᵐ y ∂harmonicMeasure U pole, y ∈ frontier U := by
    by_cases hp : pole ∈ U
    · exact ae_iff.mpr (harmonicMeasure_frontier_compl hU hp)
    · have hx : pole ∈ frontier U := by
        have hCont : Continuous (fun v : ℝ ↦ horizontalLayer v x) :=
          continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
        have hZero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
        have hIncl : (fun v : ℝ ↦ horizontalLayer v x) '' Ioi 0 ⊆ U := by
          rintro _ ⟨v,hv,rfl⟩
          apply hUpper
          change 0 < (horizontalLayer v x).ofLp (Fin.last 2)
          simpa only [horizontalLayer_height] using (mem_Ioi.mp hv)
        rw [frontier,hU.interior_eq]
        exact ⟨closure_mono hIncl (image_closure_subset_closure_image hCont
          ⟨0,hZero,horizontalLayer_zero x⟩),hp⟩
      rw [harmonicMeasure_of_notMem hU hp]
      exact (ae_dirac_iff isClosed_frontier.measurableSet).mpr hx
  let _ : IsProbabilityMeasure (harmonicMeasure U pole) := by
    rw [harmonicMeasure_eq_firstExitLaw]
    exact firstExitLaw_isProbabilityMeasure hU _ hUfin
  calc
    _ ≤ ∫⁻ y, q ∂harmonicMeasure U pole := by
      apply lintegral_mono_ae
      filter_upwards [hFront] with y hy
      have hTy : Measurable (translatePath y) :=
        measurable_translatePath.comp (measurable_const.prodMk measurable_id)
      have hSection : Prod.mk y ⁻¹' Bad = translatePath y ⁻¹' exitPoint D ⁻¹' (closedBall y s)ᶜ := by
        ext γ
        simp [Bad,not_le]
      rw [hSection, ← Measure.map_apply hTy (measurable_exitPoint hD isClosed_closedBall.measurableSet.compl),
        map_translatePath_euclideanWiener, ← Measure.map_apply (measurable_exitPoint hD)
          isClosed_closedBall.measurableSet.compl, ← firstExitLaw_eq_map_of_ae_finiteExit _ _ (hDfin y),
        ← harmonicMeasure_eq_firstExitLaw]
      exact hPoint y hy
    _ = q := by rw [lintegral_const,measure_univ,mul_one]

/-- Quantitative coupled displacement for the actual pure-high pre-grid stage.
The constants arise from the verified all-scale exterior corkscrews. -/
theorem actual_stage_grid_displacement (B : GeneratorBounds t) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
    ∀ m > 0, ∀ k : ℕ, ∀ {s : ℝ}, 2*octadicScale m*L^k ≤ s →
      rootExperiment {w | s < dist (rootObservation (horizontalRoot (mixedGraft B 1)) w)
        (rootObservation (preGridStage B m) w)} ≤ q^k := by
  obtain ⟨L,hL,q,hq,hq₁,hEscape⟩ :=
    exteriorBall_exit_displacement_of_ae_finite (n := 3) (by decide) (a := 1/8) (by norm_num)
  refine ⟨L,hL,q,hq,hq₁,?_⟩
  intro m hm k s hs
  let D := horizontalRoot (mixedGraft B 1)
  let U := preGridStage B m
  have hU := preGridStage_open B m
  have hTop := mixedGraft_topology B 1
  have hD := hTop.2.2.2.1
  have hLow := horizontalRoot_bounded_below hTop.1
  apply rootExit_far_le hU hD (preGridStage_subset B m) (preGridStage_upper B m) hLow
  intro x hx
  have hDfin (y : Ambient 3) : ∀ᵐ γ ∂euclideanWiener 3 y, exitTime D γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit_of_lower_coordinate_bound y 2 hLow
  have ht := octadicScale_pos m
  have hpow : 1 ≤ L^k := one_le_pow₀ hL.le
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ 2*octadicScale m*L^k).trans hs
  by_cases hxD : x ∈ D
  · obtain ⟨y,hy,hxy⟩ : ∃ y ∈ frontier D, dist x y < octadicScale m := by
      cases m with
      | zero => omega
      | succ n =>
        obtain ⟨y,hy,hxy⟩ := ((limiting_tail_closed_phase B 1 n).frontiers hU hD).2 x hx
        refine ⟨y,hy,hxy.trans_lt ?_⟩
        rw [octadicScale_succ]
        have hH : H₀ < (7:ℝ)/8 := by rw [H₀_exact]; norm_num
        nlinarith only [mul_lt_mul_of_pos_right hH (octadicScale_pos n)]
    have hHoles (j : ℕ) (_ : j < k) : ∃ z : Ambient 3,
        dist z y ≤ octadicScale m * L^j ∧
          ball z (1/8 * (octadicScale m * L^j)) ⊆ Dᶜ := by
      let r := octadicScale m * L^j
      have hr : 0 < r := mul_pos ht (pow_pos (zero_lt_one.trans hL) j)
      obtain ⟨_,z,_,hz⟩ := actual_limiting_corkscrews B 1 hy hr
      have hz' := hz (mem_ball_self (show 0 < r/8 by positivity))
      refine ⟨z,(mem_ball.mp hz'.2).le,?_⟩
      rw [show 1/8*r = r/8 by ring]
      exact hz.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))
    apply (measure_mono ?_).trans (hEscape hD hDfin ht ⟨hxD,mem_ball.mpr hxy⟩ k hHoles)
    intro z hz
    change z ∉ closedBall y (octadicScale m*L^k)
    intro hzy
    have hzt := dist_triangle z y x
    rw [dist_comm y x] at hzt
    apply hz
    apply mem_closedBall.mpr
    calc
      dist z x ≤ octadicScale m * L^k + octadicScale m :=
        hzt.trans (add_le_add (mem_closedBall.mp hzy) hxy.le)
      _ ≤ 2*octadicScale m*L^k := by nlinarith only [mul_le_mul_of_nonneg_left hpow ht.le]
      _ ≤ s := hs
  · rw [harmonicMeasure_of_notMem hD hxD,Measure.dirac_apply' _ isClosed_closedBall.measurableSet.compl,
      indicator_of_notMem (notMem_compl_iff.mpr (mem_closedBall_self hs₀))]
    exact bot_le

/-- At the manuscript grid spacing, the exceptional coupled displacement tends to zero. -/
theorem actual_stage_grid_displacement_tendsto (B : GeneratorBounds t) :
    Tendsto (fun m => rootExperiment {w | gridTransferScale m <
      dist (rootObservation (horizontalRoot (mixedGraft B 1)) w)
        (rootObservation (preGridStage B m) w)}) atTop (𝓝 0) := by
  obtain ⟨L,_,q,_,hq,hBound⟩ := actual_stage_grid_displacement B
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_zero ha).elim,?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).eventually_lt_const hb).exists
  obtain ⟨j,hj⟩ := (pow_unbounded_of_one_lt (2*L^k) (by norm_num : (1:ℝ)<8))
  filter_upwards [eventually_ge_atTop (j*j), eventually_gt_atTop 0] with m hm hm₀
  have h := (Nat.le_sqrt).mpr (show j*j ≤ m from hm)
  refine (hBound m hm₀ k ?_).trans_lt hk
  rw [gridTransferScale_eq]
  calc
    2*octadicScale m*L^k = octadicScale m*(2*L^k) := by ring
    _ ≤ octadicScale m*8^m.sqrt :=
      mul_le_mul_of_nonneg_left (hj.le.trans (pow_le_pow_right₀ (by norm_num) h))
        (octadicScale_pos m).le

private theorem tendsto_preGridStage_index :
    Tendsto (fun m => if m = 0 then 0 else cutoff t 1 (m-1)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (exponent t 1 j + 1)] with m hm
  have hm₀ : m ≠ 0 := by omega
  rw [ite_eq_right hm₀]
  exact ((cutoff_spec t 1 (m-1) j).mpr (by omega)).le

private theorem preGridStage_exit_convergence (B : GeneratorBounds t) :
    ∀ᵐ w ∂rootExperiment, Tendsto (fun m => rootObservation (preGridStage B m) w)
      atTop (𝓝 (rootObservation (horizontalRoot (mixedGraft B 1)) w)) := by
  filter_upwards [actual_stage_exit_convergence B 1] with w hw
  refine (hw.comp (tendsto_preGridStage_index (t := t))).congr ?_
  intro m
  cases m <;> simp [preGridStage,stage]

private theorem ae_root_exit_frontier {U : Set (Ambient 3)} (hU : IsOpen U)
    (hUpper : upperHalfSpace 2 ⊆ U) (hLow : ∀ x ∈ U, -(1/10:ℝ) ≤ x.ofLp 2) :
    ∀ᵐ w ∂rootExperiment, rootObservation U w ∈ frontier U := by
  apply ae_iff.mpr
  change rootExperiment (rootObservation U ⁻¹' (frontier U)ᶜ) = 0
  rw [rootObservation_marginal hU hLow isClosed_frontier.measurableSet.compl,rootStartingLaw,
    ← restrictedEntranceMeasure_apply hU rootFootprint isClosed_frontier.measurableSet.compl]
  exact restrictedEntranceMeasure_frontier_compl hU hUpper rootFootprint

/-- The actual aperture indicator switches on a set of vanishing root-path mass.
The statement uses the physical aperture at each exit surface. -/
theorem actual_stage_grid_aperture_switch_tendsto (B : GeneratorBounds t) :
    let D := horizontalRoot (mixedGraft B 1)
    let Aper (U : Set (Ambient 3)) := openFootprintWindow ∩ Uᶜ
    Tendsto (fun m => rootExperiment
      ((rootObservation (preGridStage B m) ⁻¹' Aper (preGridStage B m)) ∆
        (rootObservation D ⁻¹' Aper D))) atTop (𝓝 0) := by
  intro D Aper
  have hTop := mixedGraft_topology B 1
  have hD := hTop.2.2.2.1
  have hLow := horizontalRoot_bounded_below hTop.1
  have hS : ∀ᵐ w ∂rootExperiment,
      rootObservation D w ∉ frontier openFootprintWindow := by
    apply ae_iff.mpr
    simp only [not_not]
    change rootExperiment (rootObservation D ⁻¹' frontier openFootprintWindow) = 0
    rw [rootObservation_marginal hD hLow isClosed_frontier.measurableSet,rootStartingLaw]
    apply le_antisymm _ zero_le
    calc
      _ ≤ ∫⁻ x, harmonicMeasure D (planeEmbed x) (frontier openFootprintWindow) :=
        setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [← planarEntranceMeasure_apply hD isClosed_frontier.measurableSet,
          planarEntranceMeasure_frontier_openFootprintWindow_zero hTop.1 hD]
  have hA {U : Set (Ambient 3)} (hU : IsOpen U) : MeasurableSet (rootObservation U ⁻¹' Aper U) :=
    (measurable_rootObservation hU) (isOpen_openFootprintWindow.measurableSet.inter hU.measurableSet.compl)
  have hDfront := ae_root_exit_frontier hD (show upperHalfSpace 2 ⊆ D from subset_union_left) hLow
  have hUfront := ae_all_iff.mpr fun m => ae_root_exit_frontier (preGridStage_open B m)
    (preGridStage_upper B m) (fun x hx => hLow x (preGridStage_subset B m hx))
  rw [← measure_empty (μ := rootExperiment)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty
    (fun m => (hA (preGridStage_open B m)).symmDiff (hA hD))
  filter_upwards [hS,hDfront,hUfront,preGridStage_exit_convergence B] with w hSeam hD' hU' hConv
  have hDout : rootObservation D w ∉ D := by simpa only [frontier,hD.interior_eq] using hD'.2
  have hUout (m : ℕ) : rootObservation (preGridStage B m) w ∉ preGridStage B m := by
    simpa only [frontier, (preGridStage_open B m).interior_eq] using (hU' m).2
  by_cases hw : rootObservation D w ∈ openFootprintWindow
  · filter_upwards [hConv.eventually (isOpen_openFootprintWindow.mem_nhds hw)] with m hm
    have hStage : w ∈ rootObservation (preGridStage B m) ⁻¹' Aper (preGridStage B m) :=
      ⟨hm,hUout m⟩
    have hFinal : w ∈ rootObservation D ⁻¹' Aper D := ⟨hw,hDout⟩
    refine ⟨fun h => ?_,fun h => h.elim⟩
    rcases mem_symmDiff.mp h with h | h
    · exact (h.2 hFinal).elim
    · exact (h.2 hStage).elim
  · have hOutside : rootObservation D w ∈ (closure openFootprintWindow)ᶜ := by
      intro hc
      exact hSeam (by rw [frontier,isOpen_openFootprintWindow.interior_eq]; exact ⟨hc,hw⟩)
    filter_upwards [hConv.eventually (isClosed_closure.isOpen_compl.mem_nhds hOutside)] with m hm
    have hm' : rootObservation (preGridStage B m) w ∉ openFootprintWindow :=
      fun h => hm (subset_closure h)
    have hStage : w ∉ rootObservation (preGridStage B m) ⁻¹' Aper (preGridStage B m) :=
      fun h => hm' h.1
    have hFinal : w ∉ rootObservation D ⁻¹' Aper D := fun h => hw h.1
    refine ⟨fun h => ?_,fun h => h.elim⟩
    rcases mem_symmDiff.mp h with h | h
    · exact (hStage h.1).elim
    · exact (hFinal h.1).elim

/-- Both failure modes can be discarded together in the coupled grid transport. -/
theorem actual_stage_grid_bad_tendsto (B : GeneratorBounds t) :
    let D := horizontalRoot (mixedGraft B 1)
    let Aper (U : Set (Ambient 3)) := openFootprintWindow ∩ Uᶜ
    Tendsto (fun m => rootExperiment.real
      ({w | gridTransferScale m < dist (rootObservation D w)
          (rootObservation (preGridStage B m) w)} ∪
        ((rootObservation (preGridStage B m) ⁻¹' Aper (preGridStage B m)) ∆
          (rootObservation D ⁻¹' Aper D)))) atTop (𝓝 0) := by
  intro D Aper
  let Far (m : ℕ) := {w | gridTransferScale m < dist (rootObservation D w)
    (rootObservation (preGridStage B m) w)}
  let Switch (m : ℕ) := (rootObservation (preGridStage B m) ⁻¹' Aper (preGridStage B m)) ∆
    (rootObservation D ⁻¹' Aper D)
  have hF : Tendsto (fun m => rootExperiment (Far m)) atTop (𝓝 0) :=
    actual_stage_grid_displacement_tendsto B
  have hS : Tendsto (fun m => rootExperiment (Switch m)) atTop (𝓝 0) :=
    actual_stage_grid_aperture_switch_tendsto B
  have hSum : Tendsto (fun m => rootExperiment (Far m) + rootExperiment (Switch m)) atTop (𝓝 0) :=
    by simpa only [add_zero] using hF.add hS
  have hUnion : Tendsto (fun m => rootExperiment (Far m ∪ Switch m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) (fun _ => measure_union_le _ _)
  simpa only [measureReal_def,ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hUnion

end
end ABG4.MixedHighGridCoupling
