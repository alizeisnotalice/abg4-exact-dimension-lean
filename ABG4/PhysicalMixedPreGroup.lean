module

public import ABG4.PhysicalMixedAgePartition
public import ABG4.PhysicalRootContinuity
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section
namespace ABG4.PhysicalMixedPreGroup
open Set Filter Metric MeasureTheory Harmonic PhysicalStage PhysicalAge PhysicalLongLag
  MixedPhaseGeometry PhysicalMixedLayout WidthAgeGeometry SixFaces OctadicWhitney RoundedGenerator
  OrganizedSites
open scoped ENNReal Topology

/-- The actual graft immediately before all installs of exponent `k`. -/
noncomputable def preGroupGraft {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) : Set (Ambient 3) :=
  graftStage p (positiveProfile B) (tree tapered p).site
    (widthStart (layout (roundedNodeHeight tapered) p) k)

noncomputable abbrev preGroupFluid {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) : Set (Ambient 3) :=
  horizontalRoot (preGroupGraft B p k)

theorem preGroup_isOpen {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (k : ℕ) : IsOpen (preGroupFluid B p k) :=
  preWidth_open p (positiveProfile B) (layout (roundedNodeHeight tapered) p) k

theorem preGroupGraft_subset_pyramid {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (k : ℕ) : preGroupGraft B p k ⊆ horizontalPyramid :=
  graftStage_subset_horizontalPyramid p (positiveProfile B) (tree tapered p).site
    (facetIncidence B p).inside_root _

/-- The group-start comparison includes the pending width layer itself. -/
theorem preGroup_to_terminal_phases {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    ClosedPhaseComparison (preGroupFluid B p k) (horizontalRoot (mixedGraft B p))
      (H₀*octadicScale k+H₀*octadicScale k/7) := by
  let L := layout (roundedNodeHeight tapered) p
  have hStart : widthStart L k ≤ cutoff tapered p k := by
    apply Nat.le_of_not_gt
    intro hh
    have ha := (lt_widthStart_iff L k (cutoff tapered p k)).mp hh
    exact (Nat.lt_irrefl _) ((cutoff_spec tapered p k _).mpr ha.le)
  have hGroup : PhaseComparison (preGroupFluid B p k) (stage B p (cutoff tapered p k))
      (H₀*octadicScale k) := by
    refine width_group_phase B p hStart (fun i hi hi' => ?_)
    apply Nat.le_antisymm ((cutoff_spec tapered p k i).mp hi')
    by_contra! hn
    exact (Nat.not_lt_of_ge hi) ((lt_widthStart_iff L k i).mpr hn)
  have hprod := mul_nonneg H₀_pos.le (octadicScale_pos k).le
  exact (hGroup.trans (limiting_tail_phase B p k)).closed
    (add_nonneg hprod (div_nonneg hprod (by norm_num)))

noncomputable def preGroupEligible {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) : Set (Ambient 3) :=
  frontier (preGroupFluid B p k) ∩ horizontalRoot (mixedGraft B p)

theorem preGroupEligible_measurable {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    MeasurableSet (preGroupEligible B p k) :=
  isClosed_frontier.measurableSet.inter (mixedGraft_topology B p).2.2.2.1.measurableSet

theorem preGroupEligible_subset_patch {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    preGroupEligible B p k ⊆ horizontalRootPatch (preGroupGraft B p k) := by
  intro x hx
  have hOut : x ∉ preGroupFluid B p k := by
    have h := hx.1.2
    rwa [(preGroup_isOpen B p k).interior_eq] at h
  refine ⟨?_,hOut⟩
  rcases hx.2 with hx | hx
  · exact False.elim (hOut (Or.inl hx))
  · exact horizontalPyramid_subset_openFootprintWindow ((mixedGraft_topology B p).1 hx)

noncomputable def preGroupMass {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) : ℝ≥0∞ :=
  horizontalRootMeasure (preGroupGraft B p k) univ

noncomputable def preGroupFailure {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) : Set (Ambient 2 × Path (Ambient 3)) :=
  rootObservation (preGroupFluid B p k) ⁻¹' preGroupEligible B p k ∩
    rootStageContinuation (preGroupFluid B p k) ⁻¹'
      coneExcursion (horizontalRoot (mixedGraft B p)) ((Certificate.eta : ℝ)*octadicScale k)

/-- The coarse excursion at a given width costs at most theta times its
actual root mass, uniformly for all levels and for both symbols. -/
theorem actual_preGroup_failure_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    rootExperiment (preGroupFailure B p k) ≤
      ENNReal.ofReal (Certificate.theta : ℝ) * preGroupMass B p k := by
  let U := preGroupFluid B p k
  let D := horizontalRoot (mixedGraft B p)
  let r := (Certificate.eta : ℝ)*octadicScale k
  have hU : IsOpen U := preGroup_isOpen B p k
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hr : 0 < r := mul_pos (by norm_num [Certificate.eta]) (octadicScale_pos k)
  have hp := (preGroup_to_terminal_phases B p k).frontiers hU hD
  have hCharge := root_cone_excursion_charge hD hU
    (horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k))
    (preGroupEligible_measurable B p k) hr ?_
  · refine hCharge.trans (mul_le_mul_right ?_ _)
    unfold preGroupMass horizontalRootMeasure
    rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_rootObservation hU)
      (measurable_horizontalRootPatch hU)]
    exact measure_mono (preimage_mono (preGroupEligible_subset_patch B p k))
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := hp.2 x hx.1
    have hxc' : dist x c ≤ (r/4)*octadicScale 24 := hxc.trans (by
      have hh : H₀+H₀/7 ≤ (Certificate.eta : ℝ)/4*octadicScale 24 := by
        norm_num [H₀,Certificate.eps,Certificate.eta,octadicScale]
      calc
        _ = (H₀+H₀/7)*octadicScale k := by ring
        _ ≤ ((Certificate.eta : ℝ)/4*octadicScale 24)*octadicScale k :=
          mul_le_mul_of_nonneg_right hh (octadicScale_pos k).le
        _ = _ := by dsimp [r]; ring)
    obtain ⟨a,ha,L,hca,hCone⟩ :=
      actual_mixed_shellCone B p hc (show 0 < 3*r/4 by linarith)
    refine ⟨a,ha,L,?_,?_⟩
    · have h := dist_triangle x c a
      nlinarith only [h,hxc',hca]
    · rintro z ⟨hz,hza⟩
      apply hCone
      refine ⟨hz,mem_ball.mpr ?_⟩
      rw [dist_comm c a] at hca
      have hca' : dist a c ≤ r/4 := hca.trans
        (by have hh : octadicScale 24 ≤ (1/3:ℝ) := by norm_num [octadicScale]
            nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*r/4 by positivity)])
      linarith only [dist_triangle z a c,mem_ball.mp hza,hca']

private theorem preGroup_avoids_sameWidth {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k n : ℕ)
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k)
    {x : Ambient 3} (hx : x ∈ siteWindow ((tree tapered p).site n)) :
    x ∈ preGroupFluid B p k ↔ x ∈ stage B p n := by
  let L := layout (roundedNodeHeight tapered) p
  let m := widthStart L k
  let T := tree tapered p
  have hWidth : (T.site n).placement.exponent = k := (mem_widthSites_iff L k n).mp hn
  have hmn : m ≤ n := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.lt_irrefl k) (hWidth ▸ (lt_widthStart_iff L k n).mp h)
  have hStep (j : ℕ) (hj : m ≤ j) (hjn : j < n) :
      x ∉ siteCap p (positiveProfile B) (T.site j) := by
    have hk₀ : k ≤ (T.site j).placement.exponent := by
      by_contra! h
      exact (Nat.not_lt_of_ge hj) ((lt_widthStart_iff L k j).mpr h)
    have hm := (L.physical_exponent_monotone hjn.le).trans_eq hWidth
    have hSame := hm.antisymm hk₀
    intro h
    exact Set.disjoint_left.mp (disjoint_same_width B p hjn.ne (hSame.trans hWidth.symm))
      (siteCap_subset_window p (positiveProfile B) _ h) hx
  change x ∈ stage B p m ↔ _
  refine ⟨fun h => fluidStage_monotone p (positiveProfile B) T.site hmn h,?_⟩
  have hNo (j : ℕ) (hmj : m ≤ j) (hjn : j ≤ n) :
      x ∈ stage B p j → x ∈ stage B p m := by
    induction j, hmj using Nat.le_induction with
    | base => exact id
    | succ j hmj ih =>
      change x ∈ fluidStage p (positiveProfile B) (tree tapered p).site (j+1) → _
      rw [fluidStage_succ]
      exact fun h => h.elim (ih (Nat.le_of_succ_le hjn)) (fun h => (hStep j hmj hjn h).elim)
  exact hNo n hmn le_rfl

/-- Exact pre-group flatness everywhere in the actual site window. -/
theorem actual_preGroup_flat_in_window {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k n : ℕ)
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    preGroupFluid B p k ∩ siteWindow ((tree tapered p).site n) =
      siteOldFluid ((tree tapered p).site n) := by
  rw [← actual_stage_flat B p n]
  ext x
  exact ⟨fun h => ⟨(preGroup_avoids_sameWidth B p k n hn h.2).mp h.1,h.2⟩,
    fun h => ⟨(preGroup_avoids_sameWidth B p k n hn h.2).mpr h.1,h.2⟩⟩

private theorem exitPoint_outside {D : Set (Ambient 3)} (hD : IsOpen D)
    {w : Path (Ambient 3)} (hFin : exitTime D w ≠ ⊤) : exitPoint D w ∉ D := by
  let τ := (exitTime D w).toNNReal
  have hExit (t : Time) : τ ≤ t ↔ ∃ s ≤ t, w s ∉ D := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hFin, exitTime_le_iff_exists hD]
  obtain ⟨s,hs,hOut⟩ := (hExit τ).mp le_rfl
  have hτs : τ ≤ s := (hExit s).mpr ⟨s,le_rfl,hOut⟩
  simpa only [exitPoint,hs.antisymm hτs] using hOut

private theorem rootExperiment_windowMass {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) :
    horizontalRootMeasure G univ =
      rootExperiment (rootObservation (horizontalRoot G) ⁻¹' openFootprintWindow) := by
  unfold horizontalRootMeasure
  rw [Measure.restrict_apply_univ,Measure.map_apply (measurable_rootObservation hU)
    (measurable_horizontalRootPatch hU)]
  apply measure_congr
  filter_upwards [rootExit_finite hU (horizontalRoot_bounded_below hG)] with w hw
  change (_ ∧ rootObservation (horizontalRoot G) w ∉ horizontalRoot G) ↔ _
  exact and_iff_left (exitPoint_outside hU hw)

private theorem rootExperiment_ae_avoid_footprint_wall {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    ∀ᵐ w ∂rootExperiment, rootObservation (horizontalRoot G) w ∉ frontier openFootprintWindow := by
  change ∀ᵐ w ∂rootExperiment, w ∉ rootObservation (horizontalRoot G) ⁻¹' frontier openFootprintWindow
  apply measure_eq_zero_iff_ae_notMem.mp
  rw [rootObservation_marginal hU (horizontalRoot_bounded_below hG)
    isClosed_frontier.measurableSet]
  have h := planarEntranceMeasure_frontier_openFootprintWindow_zero hG hU
  rw [planarEntranceMeasure_apply hU isClosed_frontier.measurableSet] at h
  apply le_antisymm _ bot_le
  change _ ≤ (0:ℝ≥0∞)
  rw [← h]
  exact lintegral_mono' Measure.restrict_le_self (by rfl)

/-- The finite incoming root masses converge along the actual pre-width
stages, by pathwise convergence and the null original perimeter. -/
theorem tendsto_preGroupMass {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    Tendsto (preGroupMass B p) atTop (𝓝 (horizontalRootMeasure (mixedGraft B p) univ)) := by
  let G := mixedGraft B p
  let D := horizontalRoot G
  let U := preGroupFluid B p
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hG : G ⊆ horizontalPyramid := (mixedGraft_topology B p).1
  have hW := isOpen_openFootprintWindow
  have hPath := preWidth_exit_convergence p (positiveProfile B)
    (layout (roundedNodeHeight tapered) p) (facetIncidence B p).inside_root
  change ∀ᵐ w ∂rootExperiment, Tendsto (fun k => rootObservation (U k) w) atTop
    (𝓝 (rootObservation D w)) at hPath
  change Tendsto (fun k => horizontalRootMeasure (preGroupGraft B p k) univ) atTop
    (𝓝 (horizontalRootMeasure G univ))
  simp_rw [rootExperiment_windowMass (preGroupGraft_subset_pyramid B p _)
    (preGroup_isOpen B p _), rootExperiment_windowMass hG hD]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (measurable_rootObservation hD hW.measurableSet)
    (fun k => measurable_rootObservation (preGroup_isOpen B p k) hW.measurableSet)
  filter_upwards [hPath, rootExperiment_ae_avoid_footprint_wall hG hD] with w hConv hWall
  by_cases hw : rootObservation D w ∈ openFootprintWindow
  · filter_upwards [hConv.eventually (hW.mem_nhds hw)] with k hk
    exact iff_of_true hk hw
  · have hC : rootObservation D w ∈ (closure openFootprintWindow)ᶜ := by
      intro h
      apply hWall
      exact ⟨h,fun hI => hw (interior_subset hI)⟩
    filter_upwards [hConv.eventually (isClosed_closure.isOpen_compl.mem_nhds hC)] with k hk
    exact iff_of_false (fun h => hk (subset_closure h)) hw

end ABG4.PhysicalMixedPreGroup
