module

public import ABG4.FixedR42EntropyCells
public import ABG4.FixedRow256Replay

@[expose] public section
namespace ABG4.FixedR42EntropyCells

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Entropy ABG4.FixedR42EntropyStage ABG4.FixedR42EntropyBudget ABG4.FixedRow256
open ABG4.FixedExprCertificate ABG4.ModalPartialJet ABG4.Periodic ABG4.RowReplay
  ABG4.MaterializedPhase256 ABG4.FixedR42Cell Set
open scoped ContDiff

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true

theorem midpoint0 : midpointDensity c0_0 = some box0_0.midpoint := by
  decide +kernel

theorem midpoint1 : midpointDensity c0_1 = some box0_1.midpoint := by
  decide +kernel

theorem midpoint2 : midpointDensity c0_2 = some box0_2.midpoint := by
  decide +kernel

theorem midpoint3 : midpointDensity c0_3 = some box0_3.midpoint := by
  decide +kernel

theorem midpoint4 : midpointDensity c0_4 = some box0_4.midpoint := by
  decide +kernel

theorem midpoint5 : midpointDensity c0_5 = some box0_5.midpoint := by
  decide +kernel

theorem midpoint6 : midpointDensity c0_6 = some box0_6.midpoint := by
  decide +kernel

theorem midpoint7 : midpointDensity c0_7 = some box0_7.midpoint := by
  decide +kernel

end ABG4.FixedR42EntropyCells
