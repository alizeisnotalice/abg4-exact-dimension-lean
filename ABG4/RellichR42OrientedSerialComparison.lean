module

public import ABG4.RellichR42OrientedSerialSite
public import ABG4.RellichR42OrientedComparison
public import ABG4.ActualSerialSiteNearGeometry

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteNearGeometry ABG4.ActualSerialSiteNormalization
open ABG4.MixedPhaseGeometry ABG4.PhysicalGroupFlatBall ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.Rellich ABG4.RoundedGenerator ABG4.SixFaces ABG4.TaperedGenerator
open Harmonic Metric Set

noncomputable section

/-- The real serial geometry supplies the near comparison hypotheses in the
actual marked coordinates, including localization of the changed world domain. -/
theorem r42_actual_serial_orientedComparisonGeometry {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) :
    let Q := serialPlacement (taperRoot d) n
    let D := stage B 1 n
    let E := stage B 1 (n+1)
    D ⊆ E ∧ Bornology.IsBounded (E \ D) ∧
    (∀ y ∈ frontier (r42ChartDomain Q D) ∩ r42ChartDomain Q E, ‖y‖ ≤ 355/1000 ∧ y 2 = 0) ∧
    (r42ChartDomain Q D ∩ closedBall 0 (74/100) = upperHalfSpace 2 ∩ closedBall 0 (74/100)) ∧
    (∀ y ∈ r42ChartDomain Q E, ‖y‖ ≤ 39/100 → -(2*epsilon) < y 2) := by
  let Q := serialPlacement (taperRoot d) n
  let D := stage B 1 n
  let E := stage B 1 (n+1)
  have hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100) := by
    rw [show (74/100 : ℝ) = 37/50 by norm_num]
    exact actual_serial_old_comparison_closedBall B 1 n
  have hSub : E \ D ⊆ Q.chart '' closedBall 0 (355/1000:ℝ) := by
    intro y hy
    let x := Q.chart.symm y
    have hx : Q.chart x ∈ E \ D := by
      rw [Q.chart.apply_symm_apply y]
      exact hy
    refine ⟨x, ?_, Q.chart.apply_symm_apply y⟩
    rw [mem_closedBall, dist_zero_right]
    exact (actual_serial_added_unit_geometry d B n hx).1.le
  refine ⟨fluidStage_monotone _ _ _ (Nat.le_succ n),
    ((isCompact_closedBall _ _).image Q.chart.continuous).isBounded.subset hSub, ?_,
    hFlat, ?_⟩
  · rintro y ⟨hOld,hNew⟩
    rw [r42_chartDomain_frontier Q D] at hOld
    have hD : IsOpen D := fluidStage_open _ _ _ _
    have hAdd : Q.chart y ∈ E \ D :=
      ⟨hNew, fun hIn ↦ Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hOld hIn⟩
    have hNorm := (actual_serial_added_unit_geometry d B n hAdd).1
    have hy : y ∈ ball 0 (469/1000:ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hNorm.trans (by norm_num)
    exact ⟨hNorm.le, (actual_serial_old_unit_frontier d B n hy).mp hOld⟩
  · intro y hy hSmall
    have hy' : y ∈ ball 0 (469/1000:ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hSmall.trans_lt (by norm_num)
    simpa only [neg_mul] using (profile_height_depth d (r42Horizontal y)).1.trans_lt
      ((actual_serial_new_unit_domain d B n hy').mp hy)

/-- Quantitative residual and post-potential bounds for the real consecutive
serial stages, at any positive physical normalization from the old site. -/
theorem r42_actual_serial_orientedComparison {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0) :
    let Q := serialPlacement (taperRoot d) n
    let D := stage B 1 n
    let E := stage B 1 (n+1)
    let t := octadicScale Q.exponent
    (∀ y, ‖y‖ ≤ 47/100 → r42ChartPotential Q E (t*lam) y ≤ 257) ∧
    (∀ y ∈ r42ChartDomain Q E, ‖y‖ ≤ 47/100 → -2*epsilon ≤ y 2 →
      |r42ChartResidual Q D E lam y| ≤ (2:ℝ)^15*epsilon) := by
  let Q := serialPlacement (taperRoot d) n
  obtain ⟨hD,_,hUpper,_,hContD,_⟩ := r42_finite_stage_geometry B 1 n
  obtain ⟨hE,_,_,hLower,hContE,_⟩ := r42_finite_stage_geometry B 1 (n+1)
  obtain ⟨hDE,hGraft,hTrace,hFlat,hDepth⟩ := r42_actual_serial_orientedComparisonGeometry d B n
  exact ⟨fun _ hy ↦ r42_chartPotential_near_le Q hD hE hDE hUpper hLower
    hContD hContE hGraft hlam hTrace hFlat hDepth hRight hy,
    fun _ hIn hN hZ ↦ r42_chartResidual_value_bound Q hD hE hDE hUpper hLower
      hContD hContE hGraft hlam hTrace hFlat hDepth hRight hN hIn hZ⟩

#print axioms r42_actual_serial_orientedComparisonGeometry
#print axioms r42_actual_serial_orientedComparison

end

end ABG4.Periodic
