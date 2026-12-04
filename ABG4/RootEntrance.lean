module

public import ABG4.PhysicalReturns
public import ABG4.GridObservations
public import Harmonic.PlanarExit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace ABG4
open MeasureTheory Harmonic Set Filter
open scoped ENNReal Topology

/-- The planar unit footprint of the isolated marked root. -/
noncomputable def rootFootprint : Set (Ambient 2) :=
  (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun _ : Fin 2 => Icc (-(1/2:ℝ)) (1/2))

theorem measurableSet_rootFootprint : MeasurableSet rootFootprint :=
  (PiLp.volume_preserving_ofLp (Fin 2)).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem volume_rootFootprint : volume rootFootprint = 1 := by
  rw [rootFootprint, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  norm_num [Real.volume_Icc]

noncomputable def rootStartingLaw : Measure (Ambient 2) := volume.restrict rootFootprint

instance : IsProbabilityMeasure rootStartingLaw :=
  ⟨by rw [rootStartingLaw, Measure.restrict_apply_univ, volume_rootFootprint]⟩

/-- All physical stages use the same horizontal starting point and Wiener path. -/
noncomputable def rootExperiment : Measure (Ambient 2 × Path (Ambient 3)) :=
  rootStartingLaw.prod (euclideanWiener 3 0)

instance : IsProbabilityMeasure rootExperiment := by unfold rootExperiment; infer_instance

noncomputable def rootObservation (U : Set (Ambient 3)) (w : Ambient 2 × Path (Ambient 3)) :=
  exitPoint U (translatePath (planeEmbed w.1) w.2)

theorem measurable_rootObservation {U : Set (Ambient 3)} (hU : IsOpen U) :
    Measurable (rootObservation U) :=
  (measurable_exitPoint hU).comp (measurable_translatePath.comp
    (((continuous_planeEmbed 2).measurable.comp measurable_fst).prodMk measurable_snd))

/-- Marginal of the joint root experiment at each stage is the genuine
finite-plane mixture of the Brownian first-exit probabilities. -/
theorem rootObservation_marginal {U : Set (Ambient 3)} (hU : IsOpen U)
    {a : ℝ} (below : ∀ y ∈ U, a ≤ y.ofLp 2)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) :
    rootExperiment (rootObservation U ⁻¹' S) =
      ∫⁻ x, harmonicMeasure U (planeEmbed x) S ∂rootStartingLaw := by
  rw [rootExperiment, Measure.prod_apply ((measurable_rootObservation hU) hS)]
  apply lintegral_congr
  intro x
  have finite := euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) 2 below
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ finite,
    Measure.map_apply (measurable_exitPoint hU) hS, ← map_translatePath_euclideanWiener (planeEmbed x)]
  have hm : Measurable (translatePath (planeEmbed x)) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm ((measurable_exitPoint hU) hS)]
  rfl

/-- On any aperture missed by the static exterior plane, the actual finite
root experiment and every strictly positive-height pole have identical null sets. -/
theorem rootExperiment_null_iff {U : Set (Ambient 3)} (hU : IsOpen U)
    (upper : upperHalfSpace 2 ⊆ U) {a : ℝ} (below : ∀ y ∈ U, a ≤ y.ofLp 2)
    (p : Ambient 3) (hp : p ∈ upperHalfSpace 2) {S : Set (Ambient 3)} (hS : MeasurableSet S)
    (outside : ∀ x ∉ rootFootprint, planeEmbed x ∉ U ∧ planeEmbed x ∉ S) :
    harmonicMeasure U p S = 0 ↔ rootExperiment (rootObservation U ⁻¹' S) = 0 := by
  rw [rootObservation_marginal hU below hS, harmonicMeasure_null_iff_planar_entrance hU upper below p hp hS]
  rw [root_entrance_localization volume planeEmbed rootFootprint measurableSet_rootFootprint U hU S hS outside]
  rfl

/-- Along outward increasing stages in one lower slab, the coupled exit points
of the genuine root experiment converge almost surely. -/
theorem rootExperiment_stage_convergence (U : ℕ → Set (Ambient 3)) (hU : ∀ n, IsOpen (U n))
    (hMono : Monotone U) {a : ℝ} (below : ∀ y ∈ (⋃ n, U n), a ≤ y.ofLp 2) :
    ∀ᵐ w ∂rootExperiment, Tendsto (fun n => rootObservation (U n) w) atTop
      (𝓝 (rootObservation (⋃ n, U n) w)) := by
  let D := ⋃ n, U n
  let assemble (w : Ambient 2 × Path (Ambient 3)) := translatePath (planeEmbed w.1) w.2
  have hD : IsOpen D := isOpen_iUnion hU
  have hm : Measurable assemble := measurable_translatePath.comp
    (((continuous_planeEmbed 2).measurable.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {w | exitTime D (assemble w) ≠ ⊤} :=
    ((measurable_exitTime hD).comp hm) (measurableSet_singleton ⊤).compl
  have good : ∀ᵐ w ∂rootExperiment, exitTime D (assemble w) ≠ ⊤ := by
    apply (Measure.ae_prod_iff_ae_ae hs).2
    apply Eventually.of_forall
    intro x
    have ht : Measurable (translatePath (planeEmbed x)) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    have f := euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) 2 below
    rw [← map_translatePath_euclideanWiener (planeEmbed x)] at f
    exact (ae_map_iff ht.aemeasurable ((measurable_exitTime hD) (measurableSet_singleton ⊤).compl)).mp f
  exact good.mono fun w hw => tendsto_exitPoint_iUnion hU hMono (assemble w) hw

/-- Moving-grid comparison for the coupled Brownian stage and limit
observations of the finite, physically normalized plane-root experiment. -/
theorem root_stage_grid_transport {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]
    {V U : Set (Ambient 3)} (hV : IsOpen V) (hU : IsOpen U)
    (stageLabel : Ambient 3 → I) (terminalLabel : Ambient 3 → J)
    (hv : ∀ i, MeasurableSet (stageLabel ⁻¹' {i})) (hu : ∀ j, MeasurableSet (terminalLabel ⁻¹' {j}))
    (nearby : J → Finset I) (L : ℕ) (hL : 0<L) (lists : ∀ j, (nearby j).card ≤ L) :
    let X := stageLabel ∘ rootObservation V
    let Y := terminalLabel ∘ rootObservation U
    gridEntropy (fun i => rootExperiment.real (X ⁻¹' {i})) -
      gridEntropy (fun j => rootExperiment.real (Y ⁻¹' {j})) ≤ Real.log (2*L) +
        rootExperiment.real {w | X w ∉ nearby (Y w)}*Real.log (2*Fintype.card I) :=
  observed_grid_transport rootExperiment (stageLabel ∘ rootObservation V)
    (terminalLabel ∘ rootObservation U) (fun i => measurable_rootObservation hV (hv i))
    (fun j => measurable_rootObservation hU (hu j)) nearby L hL lists

end ABG4
