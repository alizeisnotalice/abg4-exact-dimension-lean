module

public import ABG4.MixedHighStageTrace
public import Harmonic.LocalizedFluxBumps

@[expose] public section

namespace ABG4.MixedHighStageFluxGrowth

open Harmonic MeasureTheory Metric MixedHighGridCoupling MixedHighStageEntropy MixedHighStageTrace
open MixedPhaseGeometry PhysicalMixedLayout RoundedGenerator Set
open scoped ENNReal

noncomputable section

private theorem profile_bound_from_geometric_exterior {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hH : 0 ≤ H)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (holes : ∀ z ∈ frontier D, ∀ r > 0, ∃ y : Ambient 3,
      dist y z ≤ r ∧ ball y ((1/8:ℝ)*r) ⊆ Dᶜ) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ z ∈ frontier D, ∀ k : ℕ, ∀ x ∈ ball z (2/(L^k)^2),
        |planarFluxPotential D x| ≤ 4/L^k + H*(q^k).toReal := by
  obtain ⟨L,hL,q,hq₀,hq₁,hExit⟩ := exteriorBall_exit_displacement_of_ae_finite
    (n := 3) (by decide) (a := 1/8) (by norm_num)
  have hL₀ : 0 < L := zero_lt_one.trans hL
  refine ⟨L,hL,q,hq₀,hq₁,?_⟩
  intro z hz k x hx
  let s := 2/(L^k)^2
  have hs : 0 < s := by positivity
  have hScale : s * L^k = 2/L^k := by dsimp [s]; field_simp
  have hsmall : s ≤ s*L^k := by nlinarith only [hs.le,one_le_pow₀ hL.le (n := k)]
  by_cases hxD : x ∈ D
  · have hBound := hExit hD (fun y => planar_ae_finiteExit y hLower) hs
      (show x ∈ D ∩ ball z s from ⟨hxD,hx⟩) k
      (fun j _ => holes z hz (s*L^j) (mul_pos hs (pow_pos hL₀ j)))
    have hProbability := ENNReal.toReal_mono (ENNReal.pow_ne_top (ne_of_lt (hq₁.trans_le le_top))) hBound
    have hEstimate := abs_meanExitHeight_sub_le_of_exit_displacement hD hUpper hLower hz hxD
      (mul_nonneg hs.le (pow_nonneg hL₀.le k))
    calc
      |planarFluxPotential D x| =
          |(planarHeight x - planarHeight z) - (meanExitHeight D x - planarHeight z)| := by
        unfold planarFluxPotential
        congr 1
        ring
      _ ≤ |planarHeight x - planarHeight z| + |meanExitHeight D x - planarHeight z| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le (planarHeight x - planarHeight z) (-(meanExitHeight D x - planarHeight z))
      _ ≤ dist x z + (s*L^k + H*(q^k).toReal) :=
        add_le_add (by
          simpa only [planarHeight,Real.dist_eq] using PiLp.dist_apply_le x z (Fin.last 2))
          (hEstimate.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hProbability hH)))
      _ ≤ (s*L^k) + (s*L^k + H*(q^k).toReal) :=
        add_le_add ((mem_ball.mp hx).le.trans hsmall) le_rfl
      _ = _ := by rw [hScale]; ring
  · rw [planarFluxPotential_eq_zero_of_notMem hD hxD,abs_zero]
    positivity

variable {t : Ambient 2 → ℝ}

/-- The true finite stage has an exterior ball at every boundary scale. -/
theorem actual_stage_exterior_balls (B : GeneratorBounds t) (m : ℕ)
    (z : Ambient 3) (hz : z ∈ frontier (preGridStage B m)) (r : ℝ) (hr : 0 < r) :
    ∃ y : Ambient 3, dist y z ≤ r ∧ ball y ((1/8:ℝ)*r) ⊆ (preGridStage B m)ᶜ := by
  have hG : Nonempty (BilateralGraphModel (preGridStage B m) z r) := by
    cases m with
    | zero => exact actual_finite_bilateral_graph B 1 0 hz hr
    | succ n => exact actual_finite_bilateral_graph B 1 (cutoff t 1 n) hz hr
  obtain ⟨M⟩ := hG
  obtain ⟨_,y,_,hy⟩ := M.corkscrews (isOpen_preGridStage B m) hz hr
  have hdy := hy (mem_ball_self (show 0 < r/8 by positivity))
  refine ⟨y,(mem_ball.mp hdy.2).le,?_⟩
  rw [show (1/8:ℝ)*r = r/8 by ring]
  exact hy.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))

theorem continuous_planarFluxPotential_preGridStage (B : GeneratorBounds t) (m : ℕ) :
    Continuous (planarFluxPotential (preGridStage B m)) := by
  apply continuous_planarFluxPotential_of_exteriorBalls (isOpen_preGridStage B m)
    (preGridStage_contains_upper B m) (preGridStage_lowerHeight B m)
  intro z hz
  exact ⟨1/8,1,by norm_num,zero_lt_one,
    fun r hr _ => actual_stage_exterior_balls B m z hz r hr⟩

/-- At every finite-stage boundary point the actual aperture flux of a ball
of radius `L^(-2k)` has an additional geometric factor beyond the radius. -/
theorem actual_finiteStage_flux_geometric_growth (B : GeneratorBounds t) (m : ℕ) :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ z ∈ frontier (preGridStage B m), ∀ k : ℕ,
        let r := ((L^k)^2)⁻¹
        (stageGridExitLaw B m).real (ball z r) ≤ C*r*(4/L^k + (1/10)*(q^k).toReal) := by
  let D := preGridStage B m
  have hD := isOpen_preGridStage B m
  have hUpper := preGridStage_contains_upper B m
  have hLower := preGridStage_lowerHeight B m
  obtain ⟨L,hL,q,hq₀,hq₁,hProfile⟩ :=
    profile_bound_from_geometric_exterior hD hUpper (by norm_num : 0 ≤ (1/10:ℝ)) hLower
      (actual_stage_exterior_balls B m)
  obtain ⟨C,hC₀,hFlux⟩ := planarFlux_upper_of_profile 2
  refine ⟨C,L,hC₀,hL,q,hq₀,hq₁,?_⟩
  intro z hz k r
  have hr : 0 < r := by dsimp [r]; positivity
  let _ : IsFiniteMeasureOnCompacts (planarEntranceMeasure hD) :=
    (planarEntranceMeasure_distributionalFlux hD hUpper hLower).1
  have hb (x : Ambient 3) (hx : x ∈ ball z (2*r)) :
      |planarFluxPotential D x| ≤ 4/L^k + (1/10)*(q^k).toReal := by
    apply hProfile z hz k x
    simpa only [r,div_eq_mul_inv] using hx
  have hUp := hFlux hD hUpper hLower z hr hb
  have hFinite : planarEntranceMeasure hD (ball z r) ≠ ⊤ :=
    measure_ne_top_of_subset ball_subset_closedBall (isCompact_closedBall z r).measure_lt_top.ne
  have hRestr : (stageGridExitLaw B m).real (ball z r) ≤ (planarEntranceMeasure hD).real (ball z r) := by
    rw [stageGridExitLaw_eq_planarFlux]
    exact ENNReal.toReal_mono hFinite (Measure.restrict_le_self _)
  refine hRestr.trans (hUp.trans_eq ?_)
  have hpow : r^(2+1:ℕ)/r^2 = r := by field_simp
  rw [hpow]

end
end ABG4.MixedHighStageFluxGrowth
