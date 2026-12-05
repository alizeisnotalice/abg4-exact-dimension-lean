module

public import ABG4.RellichR42OrientedPeriod
public import ABG4.PhysicalSerialCoreFlux

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteNormalization ABG4.MixedPhaseGeometry ABG4.PhysicalMixedLayout
open ABG4.PhysicalSerialCoreFlux ABG4.PhysicalStage ABG4.RoundedGenerator
open ABG4.SixFaces ABG4.TaperedGenerator ABG4.WidthAgeFlux
open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The marked-phase old mass equals the actual serial old-plane law on the
projected core, divided by the same old slope and squared site width. -/
theorem r42_serial_marked_alpha_eq_normalized_oldPlaneLaw {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + r • r42ChartNormal Q)) lam (Ici 0) 0) :
    let Q := serialPlacement (taperRoot d) n
    let D := stage B 1 n
    let t := octadicScale Q.exponent
    let U := r42ChartOddOld Q D lam
    (∫ p in r42MarkedCore, r42PhaseAlphaOf U (r42MarkedShift+p)) =
      (oldPlaneLaw D Q ABG4.PhysicalEdgeStrip.projectedCore).toReal/(lam*t^2) := by
  let Q := serialPlacement (taperRoot d) n
  let D := stage B 1 n
  let t := octadicScale Q.exponent
  let U := r42ChartOddOld Q D lam
  let a := fun p ↦ r42PhaseAlphaOf U (r42MarkedShift+p)
  let A := r42MarkedCore
  have ht : 0 < t := octadicScale_pos _
  obtain ⟨hD,_,hDU,hDL,hCD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨_,_,_,hFlat,_⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  have hData := r42_chartOldProfile_data Q hD hDU hDL hCD hFlat hlam hRight
  have hM := actual_serial_oldPlaneLaw_core_normalized B 1 n hlam hData
  have hI : (∫ p in A, a p) = ∫ x in ABG4.PhysicalEdgeStrip.projectedCore, r42Alpha U x :=
    r42_markedCore_horizontal_integral (r42Alpha U)
  obtain ⟨α,_,_,_,hw⟩ := hData.phase_weights
  have hPos : 0 ≤ ∫ p in A, a p := by
    apply setIntegral_nonneg measurableSet_r42MarkedCore
    intro p hp
    have h : r42MarkedShift+p ∈ r42PeriodCoreSquare :=
      r42MarkedCore_translation ▸ ⟨p,hp,rfl⟩
    have ha := hw _ h
    have he : α (r42MarkedShift+p) = a p := ha.1
    rw [← he]
    exact (by norm_num : (0:ℝ) ≤ 1/16).trans ha.2.2.1.1
  change (∫ p in A, a p) = (oldPlaneLaw D Q ABG4.PhysicalEdgeStrip.projectedCore).toReal/(lam*t^2)
  change oldPlaneLaw D Q ABG4.PhysicalEdgeStrip.projectedCore =
    ENNReal.ofReal ((lam*t^2)*∫ x in ABG4.PhysicalEdgeStrip.projectedCore,r42Alpha U x) at hM
  rw [hM, ← hI, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hlam.le (sq_nonneg _)) hPos)]
  field_simp [ht.ne',hlam.ne']

#print axioms r42_serial_marked_alpha_eq_normalized_oldPlaneLaw

end

end ABG4.Periodic
