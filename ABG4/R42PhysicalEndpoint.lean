module

public import ABG4.ActualSerialSiteLedger
public import ABG4.ActualSerialDeepAge
public import ABG4.RellichR42PhaseBudget

@[expose] public section

namespace ABG4.R42PhysicalEndpoint

open ActualSerialDeepAge ActualSerialSiteCoreArea ActualSerialSiteLedger ActualSerialSiteNormalization
open ActualSerialSiteRemovedCore
open ActualStageEntropyBalance
open Filter Finset Harmonic MeasureTheory MixedPhaseGeometry MixedSignedEndpoint Periodic
open PhysicalEdgeStrip PhysicalMixedFiniteAge PhysicalMixedLayout PhysicalStage Rellich RoundedGenerator
open SerialCoreNormalization Set TaperedGenerator WidthAgeFlux
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The periodic root data, with the numerical guards used uniformly by
the exact mixed layout and the physical site estimates. -/
structure R42PhaseGuards (T : Phase → ℝ) : Prop where
  smooth : ContDiff ℝ 1 T
  periodic : PeriodicPropagation.PhasePeriodic T
  vertical_floor : ∀ p, (1/8:ℝ) ≤ vertical p (T p)
  slope_ratio : ∀ p, (phaseU p (T p)-phaseV p (T p)/2)^2+(3/4:ℝ)*phaseV p (T p)^2 ≤
    ((79/100:ℝ)*vertical p (T p))^2
  mean : periodMean T ≤ -(Certificate.periodGain:ℝ)

/-- The same guarded root provides the actual normalized entropy decrease
and both finite-age payments for the complete pure-high process. -/
theorem exists_r42_actual_high_site_estimates {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (P : R42PhaseGuards T) :
    Nonempty (HighSiteEstimates B) := by
  have hSlope (x : Ambient 2) : ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ) :=
    PeriodicPropagation.taper_slope_from_phase_jet P.smooth.continuous P.periodic d.height d.root
      P.vertical_floor P.slope_ratio x
  have hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)) :=
    r42_roundedRiseBudget_of_phase_jet P.smooth.continuous P.periodic d.height d.root
      P.vertical_floor P.slope_ratio
  obtain ⟨H,hDecrease⟩ := exists_actualUnitSiteEstimates d B P.smooth P.periodic
    P.vertical_floor P.mean hSlope hRise
  have hRemoved (n : ℕ) : oldPlaneHit (serialPlacement (taperRoot d) n) projectedCore ⊆ removedSurface B n := by
    intro z hz
    let Q := serialPlacement (taperRoot d) n
    have hc : Q.chart.symm z ∈ serialUnitCore (taperRoot d) n := by
      change Q.chart (Q.chart.symm z) ∈ oldPlaneHit Q projectedCore
      rwa [Q.chart.apply_symm_apply]
    rw [serialUnitCore_eq_flat_graph] at hc
    have h := actual_serial_old_plane_core_subset_removed d B n hc
    change Q.chart (Q.chart.symm z) ∈ removedSurface B n at h
    rwa [Q.chart.apply_symm_apply] at h
  have hFine := actual_serial_deep_age_charge d B P.smooth P.periodic P.vertical_floor P.mean hSlope hRise
  exact ⟨highSiteEstimates_of_unit_cores_and_deep_charge B H
    (Eventually.of_forall fun _ n _ ↦ ⟨hRemoved n, (hDecrease n).symm.le⟩)
    (Eventually.of_forall fun _ n _ ↦ hFine n)⟩

/-- Exact dimension of the ordinary center-pole exit law, from the R42
periodic guards and the corresponding literal generator. -/
theorem exact_dimension_from_r42_guards {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (P : R42PhaseGuards T) :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨H⟩ := exists_r42_actual_high_site_estimates d B P
  exact actual_exact_dimension_of_site_estimates B H

end

end ABG4.R42PhysicalEndpoint
