module

public import ABG4.ActualSerialSiteGraphTrace
public import ABG4.RellichR42OrientedPlateau

@[expose] public section

namespace ABG4.ActualSerialSiteRimNear

open ActualSerialSiteAffine ActualSerialSiteGraphTrace ActualSerialSiteNearFlux
open ActualSerialSiteNearGeometry ActualSerialSiteNormalization ActualSerialStageDensity
open ActualStageEntropyBalance Filter Function Harmonic MeasureTheory MixedPhaseGeometry Periodic
open PhysicalMixedLayout PhysicalStage Rellich Set TaperedGenerator
open scoped ENNReal

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The normalized density on the actual rounded serial graph obeys the
projected Rellich square-error and square-moment bounds throughout the
measurable parts of the wider marked window. -/
theorem actual_serial_projected_flux_budget {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : Continuous T) (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d)))
    {A : Set Phase} (hA : MeasurableSet A)
    (hWin : A ⊆ rellichTraceWindow
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) (3/5) r42RimPsi) :
    let Q := serialPlacement (taperRoot d) n
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let q := unitSiteDensity B Q lam (n+1) ∘ F
    let model := fun p ↦ ‖r42ModelFluxVectorOf (r42ChartOddOld Q (stage B 1 n) lam) d (r42MarkedShift+p)‖
    (∀ᵐ p ∂volume.restrict A, model p ∈ Icc 0 2048) ∧
      IntegrableOn (fun p ↦ (q p-model p)^2) A ∧
      (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 ∧
      IntegrableOn (fun p ↦ (q p)^2) A ∧
      (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 := by
  intro Q F q model
  have hMeas : Measurable q :=
    (((measurable_serialStageDensity B (n+1)).comp Q.chart.continuous.measurable).div_const lam).comp
      (((measurableEmbedding_r42ProfileGraph (profile d)).comp
        (measurableEmbedding_r42MarkedHorizontal r42MarkedShift)).measurable)
  have hId := ae_actual_serial_marked_graph_density d B n hlam hA (fun p hp ↦ (hWin hp).2)
  obtain ⟨hBd,_,hL2,hErr,_,hQ2,hSq⟩ :=
    r42_actual_oriented_serial_plateau_trace_budget d B n hlam hRight hT hRootSlope hRootVertical
      hRise hA hWin hMeas.aestronglyMeasurable hId
  exact ⟨hBd.mono fun _ h ↦ ⟨norm_nonneg _,h.2⟩,hL2,hErr,hQ2,hSq⟩

/-- On the two actual changed rims the old and new mass and absolute
entropy bounds use Euclidean Hausdorff area in the installed chart. -/
theorem actual_serial_true_rim_bounds_with_integrability {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : Continuous T) (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let R := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let O := Q.chart ⁻¹' removedSurface B n ∩ R
    let N := Q.chart ⁻¹' replacementSurface B n ∩ R
    (IntegrableOn (fun y ↦ fluxEntropy (old y)) O (area) ∧
      IntegrableOn (fun y ↦ fluxEntropy (new y)) N (area)) ∧
    (∫ y in O, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
    (∫ y in N, new y ∂(area)) ≤ (Certificate.newRim:ℝ) ∧
    |∫ y in O, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
    |∫ y in N, fluxEntropy (new y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) := by
  intro Q old new R O N
  let A := actualSerialMarkedRim d
  have hA : MeasurableSet A :=
    (measurableEmbedding_r42MarkedHorizontal r42MarkedShift).measurable
      (measurableSet_r42ChangedRim d)
  have hWin := (actualSerialMarkedRim_subset d).trans (r42MarkedRim_subset_traceWindow d)
  obtain ⟨hBd,hErr₂,hTrace,_,_⟩ :=
    actual_serial_projected_flux_budget d B n hlam hRight hT hRootSlope hRootVertical hRise hA hWin
  let u := r42ChartOddOld Q (stage B 1 n) lam
  let model : Phase → ℝ := fun p ↦ ‖r42ModelFluxVectorOf u d (r42MarkedShift+p)‖
  have hM : Measurable model := (r42_flat_model_flux_norm_measurable u d hT).comp
    (continuous_const.add continuous_id : Continuous (r42MarkedShift + ·)).measurable
  have hFlat := (r42_actual_serial_orientedComparisonGeometry d B n).2.2.2.1
  obtain ⟨hD,_,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B 1 n
  have hU := r42_chartOldProfile_data Q hD hUpper hLower hCont hFlat hlam hRight
  exact actual_serial_rim_budgets_with_integrability_of_projected_trace d B n hlam hU
    model hM.aestronglyMeasurable hBd hErr₂ hTrace

/-- On the two actual changed rims the old and new mass and absolute
entropy bounds use Euclidean Hausdorff area in the installed chart. -/
theorem actual_serial_true_rim_bounds {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : Continuous T) (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let R := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let O := Q.chart ⁻¹' removedSurface B n ∩ R
    let N := Q.chart ⁻¹' replacementSurface B n ∩ R
    (∫ y in O, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
    (∫ y in N, new y ∂(area)) ≤ (Certificate.newRim:ℝ) ∧
    |∫ y in O, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
    |∫ y in N, fluxEntropy (new y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) :=
  (actual_serial_true_rim_bounds_with_integrability d B n hlam hRight hT hRootSlope hRootVertical hRise).2

/-- On the actual shared near surface the normalized entropy change uses
the same physical slope as the two removed and replacement surfaces.
The only mass input is the independently certified true core mass
comparison, with no assumed estimate for the shared surface. -/
theorem actual_serial_true_shared_near_bound {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : Continuous T) (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (RoundedGenerator.roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let C := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCore
    let O := Q.chart ⁻¹' removedSurface B n
    let N := Q.chart ⁻¹' replacementSurface B n
    let S := actualUnitNear d B n
    |(∫ y in N ∩ C, new y ∂(area)) - (∫ y in O ∩ C, old y ∂(area))| ≤ (Certificate.coreMass:ℝ) →
    IntegrableOn (fun y ↦ fluxEntropy (new y)-fluxEntropy (old y)) S (area) ∧
      (∫ y in S, fluxEntropy (new y)-fluxEntropy (old y) ∂(area)) ≤
        77 * max ((1:ℝ)/(2:ℝ)^27)
          ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) := by
  intro Q old new C O N S hCore
  have hA := measurableSet_actualSerialMarkedNearInner d B n
  have hWin := (actualSerialMarkedNearInner_subset_plateau d B n).trans
    (r42RimPlateau_subset_traceWindow d)
  obtain ⟨_,_,_,hInt,hSquare⟩ :=
    actual_serial_projected_flux_budget d B n hlam hRight hT hRootSlope hRootVertical hRise hA hWin
  exact actual_serial_shared_near_of_projected_trace d B n hlam hRight hInt hSquare hCore

end

end ABG4.ActualSerialSiteRimNear
