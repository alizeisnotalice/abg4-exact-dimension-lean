module

public import ABG4.ActualSerialSiteCoreArea
public import ABG4.PhysicalSerialCoreFloor

@[expose] public section

namespace ABG4.ActualSerialSiteCoreArea

open ActualSerialSiteNormalization ActualStageEntropyBalance Harmonic MeasureTheory
open MixedPhaseGeometry Periodic PhysicalEdgeStrip PhysicalMixedLayout PhysicalSerialCoreFloor
open Rellich RoundedGenerator SerialCoreNormalization Set TaperedGenerator
open scoped ContDiff

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The actual area integrals on the removed and replacement cores obey
the signed estimates from the oriented periodic calculation. -/
theorem actual_serial_true_core_budget {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : ContDiff ℝ 1 T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let O := serialUnitCore (taperRoot d) n
    let N := (Q.chart ⁻¹' replacementSurface B n) ∩ r42Horizontal ⁻¹' projectedCore
    let mass := ∫ y in O, old y ∂(area)
    |(∫ y in N, new y ∂(area))-mass| ≤ (Certificate.coreMass:ℝ) ∧
      (∫ y in N, fluxEntropy (new y) ∂(area))-(∫ y in O, fluxEntropy (old y) ∂(area)) ≤
        -(Certificate.periodGain:ℝ)*mass+(Certificate.coreEntropy:ℝ) ∧
      (Certificate.aMin:ℝ) < mass ∧ IntegrableOn (fluxEntropy ∘ old) O (area) ∧
      IntegrableOn (fluxEntropy ∘ new) N (area) := by
  intro Q old new O N mass
  obtain ⟨hOpen,_,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B 1 n
  have hFlat := (r42_actual_serial_orientedComparisonGeometry d B n).2.2.2.1
  have hData := r42_chartOldProfile_data Q hOpen hUpper hLower hCont hFlat hlam hRight
  obtain ⟨hMass,hEntropy,_,hOld,hNewMass,hNew⟩ :=
    r42_actual_oriented_marked_core_after_period d B n hlam hRight hT hTper hV hMean hRootSlope hRise
  obtain ⟨hOldMassEq,_⟩ := actual_serial_old_core_transport d B n hlam hData id
  obtain ⟨hOldEntropyEq,hOldInt⟩ := actual_serial_old_core_transport d B n hlam hData fluxEntropy
  obtain ⟨hNewMassEq,_⟩ := actual_serial_new_core_transport d B n lam id
  obtain ⟨hNewEntropyEq,hNewInt⟩ := actual_serial_new_core_transport d B n lam fluxEntropy
  simp only [id_eq] at hOldMassEq hNewMassEq
  have hFloor := r42_oriented_old_core_mass_strict hData
  have hMarkedFloor : (Certificate.aMin:ℝ) <
      ∫ p in r42MarkedCore, r42PhaseAlphaOf (r42ChartOddOld Q (stage B 1 n) lam) (r42MarkedShift+p) := by
    rw [show (∫ p in r42MarkedCore, r42PhaseAlphaOf (r42ChartOddOld Q (stage B 1 n) lam)
      (r42MarkedShift+p)) = ∫ x in projectedCore, r42Alpha (r42ChartOddOld Q (stage B 1 n) lam) x from
        r42_markedCore_horizontal_integral _]
    exact hFloor
  refine ⟨?_,?_, ?_, hOldInt.mpr hOld, hNewInt.mpr hNew⟩
  · dsimp only [mass]
    rw [hNewMassEq,hOldMassEq]
    exact hMass
  · dsimp only [mass]
    rw [hNewEntropyEq,hOldEntropyEq,hOldMassEq]
    exact hEntropy
  · dsimp only [mass]
    rw [hOldMassEq]
    exact hMarkedFloor

end

end ABG4.ActualSerialSiteCoreArea
