module

public import ABG4.R42QuarterPhysicalEndpoint
public import ABG4.QuarterParentLedger.Guards

@[expose] public section
namespace ABG4.R42QuarterFinal.Midpoint104

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked (j : ℕ) (hj : j < 8) :
    ABG4.R42QuarterPhysicalEndpoint.midpointAttachedRow ABG4.QuarterParentLedger.parentGuards.candidate (104+j) = true := by
  interval_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms checked

end ABG4.R42QuarterFinal.Midpoint104
