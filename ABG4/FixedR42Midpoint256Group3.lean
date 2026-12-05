module

public import ABG4.FixedR42Midpoint256Data
public import ABG4.FixedR42MidpointFast

@[expose] public section
namespace ABG4.FixedR42Midpoint256

open ABG4.FixedR42Entropy ABG4.FixedRow256

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

private theorem checkedFast24 : ∀ r ∈ chunk24.zip midpointBoxes24,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked24 : ∀ r ∈ chunk24.zip midpointBoxes24,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast24 r hr

private theorem checkedFast25 : ∀ r ∈ chunk25.zip midpointBoxes25,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked25 : ∀ r ∈ chunk25.zip midpointBoxes25,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast25 r hr

private theorem checkedFast26 : ∀ r ∈ chunk26.zip midpointBoxes26,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked26 : ∀ r ∈ chunk26.zip midpointBoxes26,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast26 r hr

private theorem checkedFast27 : ∀ r ∈ chunk27.zip midpointBoxes27,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked27 : ∀ r ∈ chunk27.zip midpointBoxes27,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast27 r hr

private theorem checkedFast28 : ∀ r ∈ chunk28.zip midpointBoxes28,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked28 : ∀ r ∈ chunk28.zip midpointBoxes28,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast28 r hr

private theorem checkedFast29 : ∀ r ∈ chunk29.zip midpointBoxes29,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked29 : ∀ r ∈ chunk29.zip midpointBoxes29,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast29 r hr

private theorem checkedFast30 : ∀ r ∈ chunk30.zip midpointBoxes30,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked30 : ∀ r ∈ chunk30.zip midpointBoxes30,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast30 r hr

private theorem checkedFast31 : ∀ r ∈ chunk31.zip midpointBoxes31,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked31 : ∀ r ∈ chunk31.zip midpointBoxes31,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast31 r hr

end ABG4.FixedR42Midpoint256
