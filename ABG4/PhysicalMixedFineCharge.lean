module

public import ABG4.PhysicalMixedFineEligibility

@[expose] public section
namespace ABG4.PhysicalMixedFineCharge
open Set Filter MeasureTheory Metric Harmonic PhysicalStage PhysicalAge PhysicalMixedLayout
  PhysicalMixedPreGroup PhysicalMixedFiniteAge PhysicalMixedDeepAge PhysicalMixedFineEligibility
  PhysicalEdgeFlux PhysicalEdgeStrip PhysicalEntropyNear RoundedGenerator SixFaces WidthAgeGeometry
open scoped ENNReal

theorem deepPostAgeEvent_low_zero {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n j : ℕ)
    (hLow : ¬highLabel p ((tree tapered p).site n).generation) :
    rootExperiment (deepPostAgeEvent B p n j) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr ((ae_deepPostAgeEvent_high B p n j).mono
    (fun _ h hw => hLow (h hw)))

private theorem rootExperiment_start : ∀ᵐ w ∂rootExperiment, w.2 0 = 0 := by
  have hM := (ContinuousMap.measurable_eval (0 : Time)).comp
    (measurable_snd : Measurable (fun w : Ambient 2 × Path (Ambient 3) => w.2))
  apply (Measure.ae_prod_iff_ae_ae (hM (measurableSet_singleton 0))).2
  exact Eventually.of_forall fun _ => euclideanWiener_ae_start (0 : Ambient 3)

theorem ae_deepPostAgeEvent_eligible {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n j : ℕ) :
    deepPostAgeEvent B p n j ≤ᵐ[rootExperiment]
      rootObservation (fluidStage p (positiveProfile B) (tree tapered p).site (n+1)) ⁻¹'
        actualFineEligible B p n := by
  let T := tree tapered p
  let D := horizontalRoot (mixedGraft B p)
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hPost : IsOpen post := fluidStage_open p (positiveProfile B) T.site (n+1)
  have hSub : post ⊆ D := by
    rw [show D = ⋃ m, fluidStage p (positiveProfile B) T.site m from (fluidStage_union _ _ _).symm]
    exact subset_iUnion (fun m => fluidStage p (positiveProfile B) T.site m) (n+1)
  filter_upwards [ae_deepPostAgeEvent_in_actual_graph B p n j,rootExperiment_start,
    rootExit_finite hD (horizontalRoot_bounded_below (mixedGraft_topology B p).1)]
    with w hw h0 hFin hIn
  exact ⟨hw hIn,rootObservation_frontier hPost subset_union_left h0
    (ne_top_of_le_ne_top hFin (exitTime_mono_domain hSub _))⟩

/-- The measured fine events pay the exact post-site coefficient once
the actual graph flux on the selected complete tiles is represented.
No cone or age premise remains at this step. -/
theorem actual_high_deepPostAge_sum {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hHigh : highLabel p ((tree tapered p).site n).generation)
    (cells : Finset MeshTileIndex) (hCore : completeTiles cells ⊆ projectedCore)
    {E : Set (Ambient 3)} (hE : MeasurableSet E)
    (hCover : actualFineEligible B p n ⊆ E)
    (hLocal : E ⊆ deepSiteOpen (tapered := tapered) p n ∩
      frontier (fluidStage p (positiveProfile B) (tree tapered p).site (n+1)))
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ cells, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x*modelNormal x ∧ modelJac x*modelNormal x ≤ (Certificate.ratio : ℝ)*m)
    (mActual centralDerivative : ℝ) (hDerivative : 0 ≤ centralDerivative)
    (hMass : (Certificate.aMin : ℝ) ≤ mActual)
    (periodMass : (∫ x in projectedCore, modelJac x*modelNormal x) ≤ mActual+(Certificate.P : ℝ)) :
    let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    let Q := ((tree tapered p).site n).placement
    let t := octadicScale Q.exponent
    eligibleProjectedPostLaw post E Q =
      (volume.restrict (completeTiles cells)).withDensity
        (fun x => ENNReal.ofReal ((centralDerivative*t^2)*(jac x*normal x))) →
    (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
      ENNReal.ofReal ((Certificate.actualAge : ℝ)*((centralDerivative*t^2)*mActual)) := by
  dsimp only
  intro hDensity
  let T := tree tapered p
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  let Q := (T.site n).placement
  let D := horizontalRoot (mixedGraft B p)
  let h := roundedNodeHeight tapered
  let S (j : ℕ) := (rootObservation D ⁻¹' lateChildWindows h Q j) ∩ (rootObservation post ⁻¹' E)
  have hBound := physical_fine_flux_age_total p (positiveProfile B) T.site
    (facetIncidence B p).inside_root n h cells hCore hE flux osc mActual centralDerivative hDerivative
    hMass periodMass (fun x hx => actual_high_near_fine_cone B p n hHigh (hLocal hx).1 (hLocal hx).2) hDensity
  change (∑ k ∈ Finset.range 8136, rootExperiment.real (S (56+k))) ≤ _ at hBound
  have hEvent (j : ℕ) (hj : 56 ≤ j) : rootExperiment (deepPostAgeEvent B p n j) ≤ rootExperiment (S j) := by
    apply measure_mono_ae
    filter_upwards [ae_deepPostAgeEvent_eligible B p n j] with w hw hIn
    have h' := hIn
    rw [deepPostAgeEvent,ite_eq_left hj] at h'
    exact ⟨h'.1.1.2,hCover (hw hIn)⟩
  have hEarly : (∑ j ∈ Finset.range 56, rootExperiment (deepPostAgeEvent B p n j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [deepPostAgeEvent,ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hj)),measure_empty]
  rw [show (8192:ℕ) = 56+8136 by decide,Finset.sum_range_add,hEarly,zero_add]
  refine (Finset.sum_le_sum fun j _ => hEvent (56+j) (by omega)).trans ?_
  rw [← ENNReal.ofReal_toReal
    (ENNReal.sum_ne_top.2 fun j _ => measure_ne_top rootExperiment (S (56+j)))]
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top rootExperiment (S (56+j)))]
  exact ENNReal.ofReal_le_ofReal hBound

end ABG4.PhysicalMixedFineCharge
