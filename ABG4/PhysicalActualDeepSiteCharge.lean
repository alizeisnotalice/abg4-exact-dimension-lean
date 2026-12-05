module

public import ABG4.PhysicalSerialCoreFloor
public import ABG4.PhysicalMixedFineTiles

@[expose] public section
namespace ABG4.PhysicalActualDeepSiteCharge
open Set MeasureTheory Harmonic PhysicalStage PhysicalMixedLayout PhysicalMixedFiniteAge
  PhysicalMixedFineTiles RoundedGenerator SixFaces PhysicalEdgeStrip PhysicalEdgeFlux WidthAgeFlux
  PhysicalSerialCoreFlux PhysicalSerialCoreFloor Periodic
open scoped ENNReal

/-- The high-site fine-tile estimate in units of the literal serial core
mass. Its inputs are the analytic comparison and the graph flux on the
selected tiles in the same serial normalization. -/
theorem actual_high_deep_age_le_serial_core {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ)
    (hHigh : highLabel p ((tree tapered p).site n).generation) {lam : ℝ} (hlam : 0 < lam)
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ actualFineTiles, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x*modelNormal x ∧ modelJac x*modelNormal x ≤ (Certificate.ratio : ℝ)*m) :
    let Q := ((tree tapered p).site n).placement
    let D := fluidStage p (positiveProfile B) (tree tapered p).site n
    let t := octadicScale Q.exponent
    let M := ∫ x in projectedCore, r42Alpha (r42ChartOddOld Q D lam) x
    let E := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    R42FlatOldSiteData (r42ChartOldProfile Q D (t*lam)) →
    (∫ x in projectedCore, modelJac x*modelNormal x) ≤ M+(Certificate.P:ℝ) →
    eligibleProjectedPostLaw E (actualFineTileAperture B p n) Q =
      (volume.restrict (completeTiles actualFineTiles)).withDensity
        (fun x => ENNReal.ofReal ((lam*t^2)*(jac x*normal x))) →
    (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
      ENNReal.ofReal (Certificate.actualAge : ℝ)*oldPlaneLaw D Q projectedCore := by
  dsimp only
  intro hData hPeriod hLaw
  have hM := (r42_oriented_old_core_mass_strict hData).le
  have hAge : 0 ≤ (Certificate.actualAge : ℝ) := by
    have hRat : (0:ℚ) ≤ Certificate.actualAge := by decide +kernel
    exact_mod_cast hRat
  rw [actual_serial_oldPlaneLaw_core_normalized B p n hlam hData,← ENNReal.ofReal_mul hAge]
  exact actual_fine_tile_age_sum B p n hHigh flux osc _ _ hlam.le hM hPeriod hLaw

end ABG4.PhysicalActualDeepSiteCharge
