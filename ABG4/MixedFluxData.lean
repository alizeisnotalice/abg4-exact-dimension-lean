module

public import ABG4.MixedPhaseGeometry
public import ABG4.PhysicalRootContinuity
public import ABG5.PhaseFluxDoubling
public import ABG5.LocalReturnGeometry

@[expose] public section

namespace ABG4.MixedPhaseGeometry

open Harmonic MeasureTheory Metric Set PhysicalStage PhysicalMixedLayout RoundedGenerator SixFaces
open scoped ENNReal Topology

/-- The quantitative planar-flux data extracted from a uniform outward
phase model.  The `finite_ball` field is included explicitly because the
wall-tube argument uses it independently of the doubling estimate. -/
structure MixedPlanarFluxData (D : Set (Ambient 3)) (hD : IsOpen D) where
  doublingConstant : ℝ
  doubling_pos : 0 < doublingConstant
  positive_ball : ∀ x ∈ frontier D, ∀ r > 0,
    0 < planarEntranceMeasure hD (ball x r)
  doubling : ∀ x ∈ frontier D, ∀ r > 0,
    planarEntranceMeasure hD (ball x (2*r)) ≤
      ENNReal.ofReal doublingConstant * planarEntranceMeasure hD (ball x r)
  finite_ball : ∀ x r, planarEntranceMeasure hD (ball x r) ≠ ∞

/-- Every concrete mixed root equipped with the already proved ABG5 outward
phase models has uniform positive and doubling boundary flux.  The constant
depends only on the fixed model parameters `8`, `4096`, and `64 ε`. -/
theorem mixed_planar_flux_data_of_outward_models {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (p : ℝ)
    (hmodels : ABG5.OutwardPhaseModels 2 8 4096 (64*smallError)
      (horizontalRoot (mixedGraft B p))) :
    Nonempty (MixedPlanarFluxData (horizontalRoot (mixedGraft B p))
      ((mixedGraft_topology B p).2.2.2.1)) := by
  have hK : (1:ℝ) ≤ 8 := by norm_num
  have hM : ((8:ℝ)+3)*(32*8) ≤ 4096 := by norm_num
  have hε : 0 ≤ 64*smallError := by norm_num [smallError]
  have hεK : 64*smallError ≤ 1/(16*(8:ℝ)^2) := by norm_num [smallError]
  obtain ⟨C, hC, hflux⟩ :=
    ABG5.planarEntranceMeasure_doubling_of_bilateral_phase_models 2 hK hM hε hεK
  let D := horizontalRoot (mixedGraft B p)
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  obtain ⟨floor, hfloor⟩ := hmodels.lower
  have hLower : ∀ y ∈ D, -(-floor) ≤ planarHeight y := by
    intro y hy
    simpa only [neg_neg] using hfloor y hy
  refine ⟨⟨C, hC, ?_, ?_, ?_⟩⟩
  · intro x hx r hr
    exact (hflux hD hmodels.connected hmodels.upper hLower hmodels.localModels x hx r hr).1
  · intro x hx r hr
    exact (hflux hD hmodels.connected hmodels.upper hLower hmodels.localModels x hx r hr).2
  · intro x r
    let _ := planarEntranceMeasure_finiteOnCompacts hD (horizontalRoot_bounded_below (mixedGraft_topology B p).1)
      isCompact_rootFootprint (fun _ hx => planeEmbed_outside_horizontalRoot (mixedGraft_topology B p).1 hx)
    exact measure_ne_top_of_subset ball_subset_closedBall (isCompact_closedBall x r).measure_lt_top.ne

/-- The same phase models provide the two corkscrew balls used for the
actual retained-core construction, at aperture `1/32`. -/
theorem mixed_twoSidedPhaseBalls_of_outward_models {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (p : ℝ)
    (hmodels : ABG5.OutwardPhaseModels 2 8 4096 (64*smallError)
      (horizontalRoot (mixedGraft B p))) :
    ABG5.TwoSidedPhaseBalls (horizontalRoot (mixedGraft B p)) (1/32) := by
  have hK : (1:ℝ) ≤ 8 := by norm_num
  have hε : 0 ≤ 64*smallError := by norm_num [smallError]
  have hεK : 64*smallError ≤ 1/(16*(8:ℝ)^2) := by norm_num [smallError]
  let D := horizontalRoot (mixedGraft B p)
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hMone : 1 ≤ (4096:ℝ) := by norm_num
  have hε' : 64*smallError ≤ 1/(4*(8:ℝ)) :=
    hεK.trans (one_div_le_one_div_of_le (by positivity) (by norm_num))
  convert
    ABG5.twoSidedPhaseBalls_of_local_comparison hD hK hMone hε hε' hmodels.localModels using 1
  norm_num

end ABG4.MixedPhaseGeometry
