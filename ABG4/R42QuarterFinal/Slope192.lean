module

public import ABG4.R42QuarterPhysicalEndpoint
public import ABG4.QuarterParentLedger.Guards
public import ABG4.R42SlopeVerifiedAtlas

@[expose] public section
namespace ABG4.R42QuarterFinal.Slope192

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked (j : ℕ) (hj : j < 8) :
    ABG4.R42QuarterPhysicalEndpoint.slopeAttachedRow ABG4.QuarterParentLedger.parentGuards.candidate ABG4.R42SlopeVerifiedAtlas.ledger (192+j) = true := by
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

end ABG4.R42QuarterFinal.Slope192
