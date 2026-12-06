module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block456

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered456 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 456 = true := by decide +kernel
theorem covered457 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 457 = true := by decide +kernel
theorem covered458 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 458 = true := by decide +kernel
theorem covered459 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 459 = true := by decide +kernel
theorem covered460 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 460 = true := by decide +kernel
theorem covered461 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 461 = true := by decide +kernel
theorem covered462 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 462 = true := by decide +kernel
theorem covered463 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 463 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (456+j) = true := by
  interval_cases j
  · exact covered456
  · exact covered457
  · exact covered458
  · exact covered459
  · exact covered460
  · exact covered461
  · exact covered462
  · exact covered463

#print axioms covered456
#print axioms covered457
#print axioms covered458
#print axioms covered459
#print axioms covered460
#print axioms covered461
#print axioms covered462
#print axioms covered463

end ABG4.R42SlopeVerifiedRows.Block456
