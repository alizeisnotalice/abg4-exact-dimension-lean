module

public import ABG4.TerminalApertureEntropy
public import ABG4.MixedHighStageEntropy
public import ABG4.MixedHighLocalDimension

@[expose] public section

namespace ABG4.MixedHighEntropyTransfer

open Filter Harmonic MeasureTheory MixedHighGridCoupling MixedHighStageEntropy
open OrganizedSites PhysicalMixedLayout RoundedGenerator Set SixFaces TerminalOctadicGrid
open scoped ENNReal NNReal Topology symmDiff

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- The portion of the actual exit frontier in the open root window. -/
def frontierAperture (U : Set Point) : Set Point := frontier U ∩ openFootprintWindow

private theorem measurableSet_frontierAperture (U : Set Point) :
    MeasurableSet (frontierAperture U) :=
  isClosed_frontier.measurableSet.inter isOpen_openFootprintWindow.measurableSet

private theorem frontierAperture_subset_cube {U : Set Point} (hU : IsOpen U)
    (hUpper : upperHalfSpace 2 ⊆ U) (hLower : ∀ x ∈ U, -(1/10:ℝ) ≤ x.ofLp 2) :
    frontierAperture U ⊆ TerminalOctadicGrid.cube := by
  rintro x ⟨hx,hW⟩
  have hClosed : IsClosed {y : Point | -(1/10:ℝ) ≤ y.ofLp 2} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hLow : -(1/10:ℝ) ≤ x.ofLp 2 := by
    exact closure_minimal (fun y hy => hLower y hy) hClosed (frontier_subset_closure hx)
  have hTop : x.ofLp 2 ≤ 0 := by
    apply le_of_not_gt
    intro h
    exact hx.2 (hU.interior_eq.symm ▸ hUpper h)
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change -1 ≤ x.ofLp 2 ∧ x.ofLp 2 < 1
    exact ⟨by linarith only [hLow], by linarith only [hTop]⟩
  · have h := abs_lt.mp (hW j)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private theorem frontierAperture_preimage_ae {U : Set Point} (hU : IsOpen U)
    (hUpper : upperHalfSpace 2 ⊆ U) (hLower : ∀ x ∈ U, -(1/10:ℝ) ≤ x.ofLp 2) :
    (rootObservation U ⁻¹' frontierAperture U) =ᵐ[rootExperiment]
      (rootObservation U ⁻¹' (openFootprintWindow ∩ Uᶜ)) := by
  filter_upwards [ae_root_exit_frontier hU hUpper hLower] with w hw
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [frontier, hU.interior_eq] at hw ⊢
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨hw,h.1⟩⟩

/-- The unnormalized measure of the tagged frontier aperture. -/
def frontierApertureLaw (U : Set Point) : Measure Point :=
  (rootExperiment.map (rootObservation U)).restrict (frontierAperture U)

private theorem frontierApertureLaw_eq {U : Set Point} (hU : IsOpen U)
    (hUpper : upperHalfSpace 2 ⊆ U) (hLower : ∀ x ∈ U, -(1/10:ℝ) ≤ x.ofLp 2) :
    frontierApertureLaw U = (rootExperiment.map (rootObservation U)).restrict
      (openFootprintWindow ∩ Uᶜ) := by
  apply Measure.ext
  intro S hS
  rw [frontierApertureLaw, Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.map_apply (measurable_rootObservation hU) (hS.inter (measurableSet_frontierAperture U)),
    Measure.map_apply (measurable_rootObservation hU)
      (hS.inter (isOpen_openFootprintWindow.measurableSet.inter hU.measurableSet.compl))]
  apply measure_congr
  filter_upwards [frontierAperture_preimage_ae hU hUpper hLower] with w hw
  change ((rootObservation U w ∈ S) ∧ w ∈ rootObservation U ⁻¹' frontierAperture U) ↔
    ((rootObservation U w ∈ S) ∧ w ∈ rootObservation U ⁻¹' (openFootprintWindow ∩ Uᶜ))
  exact and_congr_right (fun _ => hw)

/-- The joint root experiment records a single outside label in addition to
the physical grid on each observed frontier. -/
def taggedRootEntropy (U : Set Point) (m : ℕ) : ℝ :=
  gridEntropy (fun i => (rootExperiment.map (rootObservation U)).real
    (apertureLabel (frontierAperture U) m ⁻¹' {i}))

private theorem taggedRootEntropy_observed {U : Set Point} (hU : IsOpen U) (m : ℕ) :
    taggedRootEntropy U m =
      gridEntropy (fun i => rootExperiment.real
        ((apertureLabel (frontierAperture U) m ∘ rootObservation U) ⁻¹' {i})) := by
  have : MeasurableSingletonClass (ApertureAlphabet m) := ⟨fun i => by
    rw [measurableSet_sum_iff]
    exact ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩⟩
  unfold taggedRootEntropy
  congr 1
  funext i
  rw [measureReal_def, Measure.map_apply (measurable_rootObservation hU)
    (measurable_apertureLabel (measurableSet_frontierAperture U) m (measurableSet_singleton i))]
  rfl

private theorem taggedRootEntropy_split {U : Set Point} (hU : IsOpen U)
    (hM : 0 < (frontierApertureLaw U).real univ) (m : ℕ) :
    taggedRootEntropy U m =
      Real.binEntropy ((frontierApertureLaw U).real univ) +
        (frontierApertureLaw U).real univ * gridEntropy
          (fun i => (frontierApertureLaw U).real (label m ⁻¹' {i}) /
            (frontierApertureLaw U).real univ) := by
  let μ := rootExperiment.map (rootObservation U)
  let A := frontierAperture U
  have : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.map_apply (measurable_rootObservation hU) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hMass : (frontierApertureLaw U).real univ = μ.real A := by
    change (μ.restrict A).real univ = μ.real A
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  have h := gridEntropy_apertureLabel μ A (measurableSet_frontierAperture U) (hMass ▸ hM) m
  change taggedRootEntropy U m = _ at h
  rw [h, hMass]
  congr 2
  congr 1
  funext i
  change ((μ A)⁻¹ • μ.restrict A).real (label m ⁻¹' {i}) =
    (μ.restrict A).real (label m ⁻¹' {i}) / μ.real A
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  simp only [measureReal_def]

private theorem mixed_stageLaw_eq (B : GeneratorBounds t) (m : ℕ) :
    frontierApertureLaw (preGridStage B m) = stageGridExitLaw B m :=
  frontierApertureLaw_eq (preGridStage_open B m) (preGridStage_upper B m) fun z hz =>
    horizontalRoot_bounded_below (mixedGraft_topology B 1).1 z (preGridStage_subset B m hz)

private theorem mixed_finalLaw_eq (B : GeneratorBounds t) :
    frontierApertureLaw (horizontalRoot (mixedGraft B 1)) =
      horizontalRootMeasure (mixedGraft B 1) :=
  frontierApertureLaw_eq (mixedGraft_topology B 1).2.2.2.1 subset_union_left
    (horizontalRoot_bounded_below (mixedGraft_topology B 1).1)

/-- The normalized pure high aperture is supported on the centered grid. -/
theorem actual_terminal_ae_cube (B : GeneratorBounds t) :
    ∀ᵐ z ∂physicalRootProbability (mixedGraft B 1), z ∈ TerminalOctadicGrid.cube := by
  let G := mixedGraft B 1
  let D := horizontalRoot G
  rw [physicalRootProbability_ae, ← mixed_finalLaw_eq B, frontierApertureLaw]
  filter_upwards [ae_restrict_mem (measurableSet_frontierAperture D)] with z hz
  exact frontierAperture_subset_cube (mixedGraft_topology B 1).2.2.2.1 subset_union_left
    (horizontalRoot_bounded_below (mixedGraft_topology B 1).1) hz

/-- Joint probability of excessive displacement or different aperture membership. -/
def taggedStageFailure (B : GeneratorBounds t) (m : ℕ) : ℝ :=
  let U := preGridStage B m
  let D := horizontalRoot (mixedGraft B 1)
  rootExperiment.real
    ({w | gridTransferScale m < dist (rootObservation D w) (rootObservation U w)} ∪
      ((rootObservation U ⁻¹' frontierAperture U) ∆
        (rootObservation D ⁻¹' frontierAperture D)))

theorem taggedStageFailure_tendsto (B : GeneratorBounds t) :
    Tendsto (taggedStageFailure B) atTop (𝓝 0) := by
  refine (actual_stage_grid_bad_tendsto B).congr ?_
  intro m
  let U := preGridStage B m
  let D := horizontalRoot (mixedGraft B 1)
  have hD := (mixedGraft_topology B 1).2.2.2.1
  have hLow := horizontalRoot_bounded_below (mixedGraft_topology B 1).1
  simp only [taggedStageFailure]
  apply measureReal_congr
  filter_upwards [frontierAperture_preimage_ae (preGridStage_open B m) (preGridStage_upper B m)
    (fun z hz => hLow z (preGridStage_subset B m hz)),
    frontierAperture_preimage_ae hD (show upperHalfSpace 2 ⊆ D from subset_union_left) hLow]
    with w hwU hwD
  simp only [mem_union, mem_symmDiff, ← hwU, ← hwD]

/-- Coarsening the true stage grid and transferring on the same Brownian
paths costs only the explicit refinement and observation errors. -/
theorem actual_tagged_stageEntropy_transfer (B : GeneratorBounds t) (m : ℕ) :
    taggedRootEntropy (preGridStage B m) m -
      taggedRootEntropy (horizontalRoot (mixedGraft B 1)) (m-m.sqrt) ≤
      Real.log 2 + 3*(m.sqrt : ℝ)*Real.log 8 + Real.log 54 +
        taggedStageFailure B m * Real.log (2*Fintype.card (ApertureAlphabet (m-m.sqrt))) := by
  let U := preGridStage B m
  let D := horizontalRoot (mixedGraft B 1)
  let n := m-m.sqrt
  have hU := preGridStage_open B m
  have hD := (mixedGraft_topology B 1).2.2.2.1
  have hLow := horizontalRoot_bounded_below (mixedGraft_topology B 1).1
  have hUC := frontierAperture_subset_cube hU (preGridStage_upper B m)
    (fun z hz => hLow z (preGridStage_subset B m hz))
  have hDC := frontierAperture_subset_cube hD (show upperHalfSpace 2 ⊆ D from subset_union_left) hLow
  have : IsProbabilityMeasure (rootExperiment.map (rootObservation U)) := ⟨by
    rw [Measure.map_apply (measurable_rootObservation hU) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hCoarse := coarsen_apertureEntropy_le (rootExperiment.map (rootObservation U))
    (measurableSet_frontierAperture U) hUC (n := n) (m := m) (Nat.sub_le _ _)
  change taggedRootEntropy U m - taggedRootEntropy U n ≤ _ at hCoarse
  rw [show m-n = m.sqrt by dsimp only [n]; have := Nat.sqrt_le_self m; omega] at hCoarse
  have hCouple := apertureEntropy_transport rootExperiment (rootObservation U) (rootObservation D)
    (measurable_rootObservation hU) (measurable_rootObservation hD)
    (measurableSet_frontierAperture U) (measurableSet_frontierAperture D) hUC hDC n 1
  rw [← taggedRootEntropy_observed hU, ← taggedRootEntropy_observed hD] at hCouple
  norm_num only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hCouple
  have hBad :
      rootExperiment.real
        ({w | radius n < dist (rootObservation U w) (rootObservation D w)} ∪
          ((rootObservation U ⁻¹' frontierAperture U) ∆ (rootObservation D ⁻¹' frontierAperture D))) =
      taggedStageFailure B m := by
    simp only [taggedStageFailure, gridTransferScale, radius, PhysicalStage.octadicScale,
      n, U, D, dist_comm]
  rw [hBad] at hCouple
  dsimp only [n, U, D] at hCoarse hCouple
  linarith only [hCoarse,hCouple]

private theorem frontierApertureLaw_mass {U : Set Point} (hU : IsOpen U) :
    (frontierApertureLaw U).real univ =
      rootExperiment.real (rootObservation U ⁻¹' frontierAperture U) := by
  rw [frontierApertureLaw, measureReal_def, Measure.restrict_apply_univ,
    Measure.map_apply (measurable_rootObservation hU) (measurableSet_frontierAperture U),
    measureReal_def]

/-- The actual unnormalized finite-stage masses converge to the limiting
root-aperture mass in the same experiment. -/
theorem actual_stage_apertureMass_tendsto (B : GeneratorBounds t) :
    Tendsto (fun m => (stageGridExitLaw B m).real univ) atTop
      (𝓝 ((horizontalRootMeasure (mixedGraft B 1)).real univ)) := by
  let D := horizontalRoot (mixedGraft B 1)
  let U := preGridStage B
  have hD := (mixedGraft_topology B 1).2.2.2.1
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (taggedStageFailure_tendsto B) (fun _ => dist_nonneg) ?_
  intro m
  change dist ((stageGridExitLaw B m).real univ) ((horizontalRootMeasure (mixedGraft B 1)).real univ) ≤ _
  rw [← mixed_stageLaw_eq B m, ← mixed_finalLaw_eq B,
    frontierApertureLaw_mass (preGridStage_open B m), frontierApertureLaw_mass hD, Real.dist_eq]
  have hA := (measurable_rootObservation (preGridStage_open B m))
    (measurableSet_frontierAperture (U m))
  have hB := (measurable_rootObservation hD) (measurableSet_frontierAperture D)
  exact (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
    hB.nullMeasurableSet).trans <| measureReal_mono Set.subset_union_right (measure_ne_top _ _)

private theorem tendsto_sqrt_nat_div :
    Tendsto (fun m : ℕ => (m.sqrt : ℝ)/(m : ℝ)) atTop (𝓝 0) := by
  have hSq : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop (k*k)).mono fun m hm => Nat.le_sqrt.mpr hm
  have hInv : Tendsto (fun m : ℕ => (m.sqrt : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hSq)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
  · exact Eventually.of_forall fun m => by positivity
  · filter_upwards [hSq.eventually (eventually_ge_atTop 1)] with m hm
    have hm' : (0 : ℝ) < m := by
      exact_mod_cast (show 0 < m from lt_of_lt_of_le (by omega : 0 < m.sqrt) (Nat.sqrt_le_self m))
    have hp : (0 : ℝ) < m.sqrt := by exact_mod_cast (show 0 < m.sqrt by omega)
    rw [← one_div]
    apply (div_le_div_iff₀ hm' hp).mpr
    rw [one_mul]
    exact_mod_cast Nat.sqrt_le m

private theorem log_apertureAlphabet_le (n : ℕ) :
    Real.log (2*Fintype.card (ApertureAlphabet n)) ≤ (3*(n : ℝ)+3)*Real.log 8 := by
  have hPos : 0 < (8 : ℝ)^n := by positivity
  have hOne : 1 ≤ (8 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hCube : 1 ≤ ((8 : ℝ)^n)^3 := one_le_pow₀ hOne
  calc
    _ ≤ Real.log ((8 : ℝ)^(n*3+3)) := by
      apply Real.log_le_log (by positivity)
      rw [card_apertureAlphabet, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
        pow_add, pow_mul]
      norm_num only [Nat.cast_ofNat, Nat.cast_one]
      convert (show 2+16*((8:ℝ)^n)^3 ≤ ((8:ℝ)^n)^3*512 by linarith only [hCube]) using 1
      ring
    _ = _ := by rw [Real.log_pow, Nat.cast_add, Nat.cast_mul]; norm_num; ring

private def errorRate (B : GeneratorBounds t) (m : ℕ) : ℝ :=
  (2*Real.log 2+Real.log 54)/(m : ℝ) + 3*Real.log 8*((m.sqrt : ℝ)/(m : ℝ)) +
    6*Real.log 8*taggedStageFailure B m

private theorem errorRate_tendsto (B : GeneratorBounds t) :
    Tendsto (errorRate B) atTop (𝓝 0) := by
  unfold errorRate
  have hInv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [errorRate, div_eq_mul_inv, mul_zero, add_zero] using
    ((hInv.const_mul (2*Real.log 2+Real.log 54)).add
      (tendsto_sqrt_nat_div.const_mul (3*Real.log 8))).add
        ((taggedStageFailure_tendsto B).const_mul (6*Real.log 8))

private theorem tagged_transfer_error_le (B : GeneratorBounds t) {m : ℕ} (hm : 0 < m) :
    Real.log 2 + (taggedRootEntropy (preGridStage B m) m -
      taggedRootEntropy (horizontalRoot (mixedGraft B 1)) (m-m.sqrt)) ≤
      (m : ℝ)*errorRate B m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : (3*((m-m.sqrt : ℕ) : ℝ)+3) ≤ 6*(m : ℝ) := by
    have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h₂ : ((m-m.sqrt : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m m.sqrt
    linarith
  have hL := (log_apertureAlphabet_le (m-m.sqrt)).trans
    (mul_le_mul_of_nonneg_right hC (Real.log_nonneg (by norm_num)))
  have hErr := mul_le_mul_of_nonneg_left hL (show 0 ≤ taggedStageFailure B m from measureReal_nonneg)
  have h := actual_tagged_stageEntropy_transfer B m
  suffices (m : ℝ)*errorRate B m = 2*Real.log 2+Real.log 54 +
      3*(m.sqrt : ℝ)*Real.log 8 + taggedStageFailure B m*(6*(m : ℝ)*Real.log 8) by
    rw [this]
    linarith only [h,hErr]
  unfold errorRate
  field_simp

/-- The signed entropy decrement of the actual smooth-stage law transfers
to the true pure high aperture dimension. All stage densities refer to
the same Brownian root experiment used by the limiting law. -/
theorem actual_stage_decrement_le_high_dimension (B : GeneratorBounds t) {d : ℝ≥0}
    (hDim : ∀ᵐ z ∂physicalRootProbability (mixedGraft B 1),
      Tendsto (localDimensionQuotient (physicalRootProbability (mixedGraft B 1)) z)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    (E : ℕ → ℝ)
    (hStage : ∀ᶠ m in atTop, ∃ f : Point → ℝ,
      stageGridExitLaw B m = (MixedHighStageArea.stageSurfaceMeasure B m).withDensity
        (fun z => ENNReal.ofReal (f z)) ∧
      Integrable f (MixedHighStageArea.stageSurfaceMeasure B m) ∧
      Integrable (fun z => f z*Real.log (f z)) (MixedHighStageArea.stageSurfaceMeasure B m) ∧
      (0 ≤ᵐ[MixedHighStageArea.stageSurfaceMeasure B m] f) ∧
      (∫ z, f z*Real.log (f z) ∂MixedHighStageArea.stageSurfaceMeasure B m) ≤
        -((horizontalRootMeasure (mixedGraft B 1)).real univ * (m : ℝ)*E m))
    (x : ℝ) (hx : ∀ᶠ m in atTop, x ≤ E m) : x ≤ ((d : ℝ)-2)*Real.log 8 := by
  let G := mixedGraft B 1
  let D := horizontalRoot G
  let U := preGridStage B
  let M := (horizontalRootMeasure G).real univ
  let Mm (m : ℕ) := (stageGridExitLaw B m).real univ
  let μ := physicalRootProbability G
  let C := MixedHighStageArea.gridCapConstant
  have hM₀ := horizontalRootMeasure_univ_pos (mixedGraft_topology B 1).1
    (mixedGraft_topology B 1).2.2.2.1
  have hM : 0 < M := ENNReal.toReal_pos hM₀.ne' (measure_ne_top _ _)
  have : IsProbabilityMeasure μ := physicalRootProbability_isProbabilityMeasure hM₀.ne'
  have hMass : Tendsto Mm atTop (𝓝 M) := actual_stage_apertureMass_tendsto B
  have hFinalMass : (frontierApertureLaw D).real univ = M := by rw [mixed_finalLaw_eq B]
  have hFinal (m : ℕ) :
      taggedRootEntropy D m = Real.binEntropy M +
        M*gridEntropy (fun i => μ.real (label m ⁻¹' {i})) := by
    rw [taggedRootEntropy_split (mixedGraft_topology B 1).2.2.2.1
      (hFinalMass.symm ▸ hM), mixed_finalLaw_eq B]
    congr 2
    congr 1
    funext i
    change (horizontalRootMeasure G).real (label m ⁻¹' {i}) / M =
      ((horizontalRootMeasure G univ)⁻¹ • horizontalRootMeasure G).real (label m ⁻¹' {i})
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    simp only [M, measureReal_def]
  have hLog : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  by_contra! hGap
  let ε := (x-((d : ℝ)-2)*Real.log 8)/(2*Real.log 8)
  have hε : 0 < ε := div_pos (sub_pos.mpr hGap) (by positivity)
  have hGapEq : ε*(2*Real.log 8) = x-((d : ℝ)-2)*Real.log 8 :=
    div_mul_cancel₀ _ (by positivity)
  have hHighEntropy := tendsto_gridTransferIndex.eventually
    (eventually_octadic_terminalEntropy_le μ (actual_terminal_ae_cube B) hDim ε hε)
  have hL (m : ℕ) : (m-m.sqrt : ℕ) ≤ m := Nat.sub_le _ _
  let L (m : ℕ) := Mm m*(2*Real.log 8) + M*x +
    Mm m*((Real.log (Mm m)-Real.log C)/(m : ℝ))
  let R (m : ℕ) := M*((d : ℝ)+ε)*Real.log 8 + errorRate B m
  have hIneq : ∀ᶠ m in atTop, L m ≤ R m := by
    filter_upwards [hStage,hx,hMass.eventually_const_lt hM,hHighEntropy,
      eventually_gt_atTop (0 : ℕ)] with m hStage hx hmM hHigh hm
    obtain ⟨f,hDensity,hf,hE,h₀,hDec⟩ := hStage
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hLo := actual_preGridStage_exit_grid_entropy_lower B m hDensity hf hE h₀ hmM hDec
    change 2*(m : ℝ)*Real.log 8 + Real.log (Mm m)-Real.log C +
      (M*(m : ℝ)*E m)/Mm m ≤ gridEntropy _ at hLo
    have hLow := mul_le_mul_of_nonneg_left hLo hmM.le
    have hStageSplit := taggedRootEntropy_split (preGridStage_open B m)
      ((mixed_stageLaw_eq B m).symm ▸ hmM) m
    rw [mixed_stageLaw_eq B] at hStageSplit
    have hmM_one : Mm m ≤ 1 := by
      rw [show Mm m = (frontierApertureLaw (U m)).real univ from (congrArg (fun ν : Measure Point =>
        ν.real univ) (mixed_stageLaw_eq B m)).symm,
        frontierApertureLaw_mass (preGridStage_open B m)]
      exact measureReal_le_one
    have hb := Real.binEntropy_nonneg hmM.le hmM_one
    have hDiv : Mm m*(M*(m : ℝ)*E m/Mm m) = M*(m : ℝ)*E m := by
      rw [mul_comm, div_mul_cancel₀ _ hmM.ne']
    have hMain : (m : ℝ)*L m ≤ taggedRootEntropy (U m) m := by
      rw [mul_add, hDiv] at hLow
      simp only [L]
      have hAlgebra : (m : ℝ)*(Mm m*(2*Real.log 8)+M*x+
          Mm m*((Real.log (Mm m)-Real.log C)/(m : ℝ))) =
          Mm m*(2*(m : ℝ)*Real.log 8+Real.log (Mm m)-Real.log C)+M*(m : ℝ)*x := by
        field_simp
        ring
      rw [hAlgebra]
      have hX := mul_le_mul_of_nonneg_left hx (mul_nonneg hM.le hm'.le)
      linarith only [hLow,hStageSplit,hb,hX]
    have hCast : ((m-m.sqrt : ℕ) : ℝ) ≤ m := by exact_mod_cast hL m
    have hHigh' := hHigh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCast hLog.le) (add_nonneg d.2 hε.le))
    have hF : taggedRootEntropy D (m-m.sqrt) ≤
        Real.log 2 + M*(((d : ℝ)+ε)*((m : ℝ)*Real.log 8)) := by
      rw [hFinal]
      exact add_le_add Real.binEntropy_le_log_two (mul_le_mul_of_nonneg_left hHigh' hM.le)
    have hErr := tagged_transfer_error_le B hm
    apply (mul_le_mul_iff_of_pos_left hm').mp
    change (m : ℝ)*L m ≤ (m : ℝ)*R m
    have hR : (m : ℝ)*R m = M*(((d : ℝ)+ε)*((m : ℝ)*Real.log 8)) +
        (m : ℝ)*errorRate B m := by unfold R; ring
    rw [hR]
    linarith only [hMain,hF,hErr]
  have hInv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLogs : Tendsto (fun m => Real.log (Mm m)-Real.log C) atTop
      (𝓝 (Real.log M-Real.log C)) := (hMass.log hM.ne').sub_const _
  have hLlim : Tendsto L atTop (𝓝 (M*(2*Real.log 8)+M*x)) := by
    simpa only [L, div_eq_mul_inv, mul_zero, add_zero] using
      ((hMass.mul_const (2*Real.log 8)).add_const (M*x)).add (hMass.mul (hLogs.mul hInv))
  have hRlim : Tendsto R atTop (𝓝 (M*((d : ℝ)+ε)*Real.log 8)) := by
    simpa only [R, add_zero] using (errorRate_tendsto B).const_add (M*((d : ℝ)+ε)*Real.log 8)
  have hLimit := le_of_tendsto_of_tendsto hLlim hRlim hIneq
  have hRate : (2*Real.log 8+x) ≤ ((d : ℝ)+ε)*Real.log 8 := by
    apply (mul_le_mul_iff_of_pos_left hM).mp
    linarith [show M*(2*Real.log 8+x) = M*(2*Real.log 8)+M*x by ring,
      show M*(((d : ℝ)+ε)*Real.log 8) = M*((d : ℝ)+ε)*Real.log 8 by ring]
  nlinarith only [hRate,hGapEq,mul_pos hε hLog]

end
end ABG4.MixedHighEntropyTransfer
