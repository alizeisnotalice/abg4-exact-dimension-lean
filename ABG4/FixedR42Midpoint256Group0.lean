module

public import ABG4.FixedR42Midpoint256Data
public import ABG4.FixedR42MidpointFast

@[expose] public section
namespace ABG4.FixedR42Midpoint256

open ABG4.FixedR42Entropy ABG4.FixedRow256

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

private theorem checkedFast0 : ∀ r ∈ chunk0.zip midpointBoxes0,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked0 : ∀ r ∈ chunk0.zip midpointBoxes0,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast0 r hr

private theorem checkedFast1 : ∀ r ∈ chunk1.zip midpointBoxes1,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked1 : ∀ r ∈ chunk1.zip midpointBoxes1,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast1 r hr

private theorem checkedFast2 : ∀ r ∈ chunk2.zip midpointBoxes2,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked2 : ∀ r ∈ chunk2.zip midpointBoxes2,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast2 r hr

private theorem checkedFast3 : ∀ r ∈ chunk3.zip midpointBoxes3,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked3 : ∀ r ∈ chunk3.zip midpointBoxes3,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast3 r hr

private theorem checkedFast4 : ∀ r ∈ chunk4.zip midpointBoxes4,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked4 : ∀ r ∈ chunk4.zip midpointBoxes4,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast4 r hr

private theorem checkedFast5 : ∀ r ∈ chunk5.zip midpointBoxes5,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked5 : ∀ r ∈ chunk5.zip midpointBoxes5,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast5 r hr

private theorem checkedFast6 : ∀ r ∈ chunk6.zip midpointBoxes6,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked6 : ∀ r ∈ chunk6.zip midpointBoxes6,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast6 r hr

private theorem checkedFast7 : ∀ r ∈ chunk7.zip midpointBoxes7,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked7 : ∀ r ∈ chunk7.zip midpointBoxes7,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast7 r hr

end ABG4.FixedR42Midpoint256
