module

public import ABG4.FixedR42Midpoint256Data
public import ABG4.FixedR42MidpointFast

@[expose] public section
namespace ABG4.FixedR42Midpoint256

open ABG4.FixedR42Entropy ABG4.FixedRow256

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option profiler true

private theorem checkedFast8 : ∀ r ∈ chunk8.zip midpointBoxes8,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked8 : ∀ r ∈ chunk8.zip midpointBoxes8,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast8 r hr

private theorem checkedFast9 : ∀ r ∈ chunk9.zip midpointBoxes9,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked9 : ∀ r ∈ chunk9.zip midpointBoxes9,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast9 r hr

private theorem checkedFast10 : ∀ r ∈ chunk10.zip midpointBoxes10,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked10 : ∀ r ∈ chunk10.zip midpointBoxes10,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast10 r hr

private theorem checkedFast11 : ∀ r ∈ chunk11.zip midpointBoxes11,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked11 : ∀ r ∈ chunk11.zip midpointBoxes11,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast11 r hr

private theorem checkedFast12 : ∀ r ∈ chunk12.zip midpointBoxes12,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked12 : ∀ r ∈ chunk12.zip midpointBoxes12,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast12 r hr

private theorem checkedFast13 : ∀ r ∈ chunk13.zip midpointBoxes13,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked13 : ∀ r ∈ chunk13.zip midpointBoxes13,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast13 r hr

private theorem checkedFast14 : ∀ r ∈ chunk14.zip midpointBoxes14,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked14 : ∀ r ∈ chunk14.zip midpointBoxes14,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast14 r hr

private theorem checkedFast15 : ∀ r ∈ chunk15.zip midpointBoxes15,
    midpointDensityFast r.1 = some r.2 := by
  decide +kernel

theorem checked15 : ∀ r ∈ chunk15.zip midpointBoxes15,
    midpointDensity r.1 = some r.2 := by
  intro r hr
  rw [← midpointDensityFast_eq]
  exact checkedFast15 r hr

end ABG4.FixedR42Midpoint256
