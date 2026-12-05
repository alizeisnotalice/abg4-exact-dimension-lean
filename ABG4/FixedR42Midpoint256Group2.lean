module

public import ABG4.FixedR42Midpoint256Data
public import ABG4.FixedR42MidpointFast

@[expose] public section
namespace ABG4.FixedR42Midpoint256

open ABG4.FixedR42Entropy ABG4.FixedRow256

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

private theorem checkedFast16 : ∀ r ∈ chunk16.zip midpointBoxes16,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked16 : ∀ r ∈ chunk16.zip midpointBoxes16,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast16 r hr

private theorem checkedFast17 : ∀ r ∈ chunk17.zip midpointBoxes17,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked17 : ∀ r ∈ chunk17.zip midpointBoxes17,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast17 r hr

private theorem checkedFast18 : ∀ r ∈ chunk18.zip midpointBoxes18,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked18 : ∀ r ∈ chunk18.zip midpointBoxes18,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast18 r hr

private theorem checkedFast19 : ∀ r ∈ chunk19.zip midpointBoxes19,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked19 : ∀ r ∈ chunk19.zip midpointBoxes19,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast19 r hr

private theorem checkedFast20 : ∀ r ∈ chunk20.zip midpointBoxes20,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked20 : ∀ r ∈ chunk20.zip midpointBoxes20,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast20 r hr

private theorem checkedFast21 : ∀ r ∈ chunk21.zip midpointBoxes21,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked21 : ∀ r ∈ chunk21.zip midpointBoxes21,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast21 r hr

private theorem checkedFast22 : ∀ r ∈ chunk22.zip midpointBoxes22,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked22 : ∀ r ∈ chunk22.zip midpointBoxes22,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast22 r hr

private theorem checkedFast23 : ∀ r ∈ chunk23.zip midpointBoxes23,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked23 : ∀ r ∈ chunk23.zip midpointBoxes23,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast23 r hr

end ABG4.FixedR42Midpoint256
