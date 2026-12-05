module

public import ABG4.SerialCoreRenewal
public import ABG4.PhysicalActualFiniteAge

@[expose] public section

namespace ABG4.SerialCoreNormalization

open ActualSerialSiteNormalization ActualSerialSiteStageInput ActualStageEntropyBalance
open Filter Finset Harmonic MeasureTheory MixedPhaseGeometry MixedSignedEndpoint
open OrganizedSites PhysicalActualFiniteAge PhysicalEdgeStrip PhysicalGroupFluxLaw
open PhysicalMixedFiniteAge PhysicalMixedLayout PhysicalStage RoundedGenerator SerialCoreRenewal
open Set SixFaces WidthAgeFlux WidthAgeGeometry
open scoped ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The old unit core is the pullback of the observed planar aperture. -/
def serialUnitCore (t : Ambient 2 → ℝ) (n : ℕ) : Set (Ambient 3) :=
  let Q := serialPlacement t n
  Q.chart ⁻¹' oldPlaneHit Q projectedCore

/-- The observed old core mass has the exact physical area and amplitude
factor times the normalized density integral. -/
theorem serialCoreLaw_real_eq_unitCore (B : GeneratorBounds t) (n : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (hRemoved : oldPlaneHit (serialPlacement t n) projectedCore ⊆ removedSurface B n) :
    let Q := serialPlacement t n
    (oldPlaneLaw (stage B 1 n) Q).real projectedCore =
      octadicScale Q.exponent ^ 2 * lam *
        ∫ y in serialUnitCore t n, unitSiteDensity B Q lam n y ∂(area) := by
  intro Q
  let A := oldPlaneHit Q projectedCore
  have hA := measurableSet_oldPlaneHit Q measurableSet_projectedCore
  have hFront : A ⊆ frontier (stage B 1 n) := fun x hx => (hRemoved hx).1
  have hWin : A ⊆ openFootprintWindow := by
    have hd : (Certificate.d : ℝ) < 1/2 := by norm_num [Certificate.d,Certificate.a,Certificate.w]
    rw [show A = oldPlaneHit ((tree t 1).site n).placement projectedCore from rfl,
      ← square_d_eq_projectedCore]
    exact actual_oldPlaneHit_square_subset_footprint B 1 n hd
  have hG := graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n
  have hPhysical := oldPlaneLaw_eq_planarEntrance_of_subset_footprint hG (site_open B n) Q
    measurableSet_projectedCore hWin
  change oldPlaneLaw (stage B 1 n) Q projectedCore = siteFlux B n A at hPhysical
  rw [measureReal_def, hPhysical, ← measureReal_def]
  exact serialFlux_real_eq_unitSiteDensity_integral B Q n hlam hA hFront

/-- A signed estimate at the literal unit core controls the physical
serial core charge. -/
theorem physicalSiteDecrease_controls_serial_core (B : GeneratorBounds t) (H : UnitSiteEstimates B) (n : ℕ)
    (hRemoved : oldPlaneHit (serialPlacement t n) projectedCore ⊆ removedSurface B n)
    (hLocal : coreRate * (∫ y in serialUnitCore t n,
      unitSiteDensity B (serialPlacement t n) (H.slope n) n y ∂(area)) ≤ H.decrease n) :
    coreRate * (oldPlaneLaw (stage B 1 n) (serialPlacement t n) projectedCore).toReal ≤
      physicalSiteDecrease H n := by
  let Q := serialPlacement t n
  let c := octadicScale Q.exponent ^ 2 * H.slope n
  let m := ∫ y in serialUnitCore t n, unitSiteDensity B Q (H.slope n) n y ∂(area)
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (H.positive_slope n).le
  have hMass := serialCoreLaw_real_eq_unitCore B n (H.positive_slope n) hRemoved
  change (oldPlaneLaw (stage B 1 n) Q projectedCore).toReal = c*m at hMass
  have hScale := mul_le_mul_of_nonneg_left hLocal hc
  change c*(coreRate*m) ≤ c*H.decrease n at hScale
  change coreRate*(oldPlaneLaw (stage B 1 n) Q projectedCore).toReal ≤ c*H.decrease n
  rw [hMass, show coreRate*(c*m) = c*(coreRate*m) by ring]
  exact hScale

/-- The measured deep post-site charge gives the remaining finite-age
input. The local core decrease pays both actual root core masses. -/
def highSiteEstimates_of_unit_cores_and_deep_charge (B : GeneratorBounds t) (H : UnitSiteEstimates B)
    (hLocal : ∀ᶠ k in atTop, ∀ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
      oldPlaneHit (serialPlacement t n) projectedCore ⊆ removedSurface B n ∧
      coreRate*(∫ y in serialUnitCore t n,
        unitSiteDensity B (serialPlacement t n) (H.slope n) n y ∂(area)) ≤ H.decrease n)
    (hFine : ∀ᶠ k in atTop, ∀ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
      (∑ j ∈ range 8192, rootExperiment (deepPostAgeEvent B 1 n j)) ≤
        ENNReal.ofReal (Certificate.actualAge : ℝ) *
          oldPlaneLaw (stage B 1 n) (serialPlacement t n) projectedCore) :
    HighSiteEstimates B :=
  highSiteEstimates_of_actual_unit_sites B H
    (hLocal.mono fun _ hk n hn =>
      physicalSiteDecrease_controls_serial_core B H n (hk n hn).1 (hk n hn).2)
    (hFine.mono fun k hk => actual_mixed_finite_age_sum_of_deep_analytic_charge B 1 k hk)

end
end ABG4.SerialCoreNormalization
