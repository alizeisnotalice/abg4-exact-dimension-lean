module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block488

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered488 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 488 = true := by decide +kernel
theorem covered489 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 489 = true := by decide +kernel
theorem covered490 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 490 = true := by decide +kernel
theorem covered491 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 491 = true := by decide +kernel
theorem covered492 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 492 = true := by decide +kernel
theorem covered493 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 493 = true := by decide +kernel
theorem covered494 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 494 = true := by decide +kernel
theorem covered495 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 495 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (488+j) = true := by
  interval_cases j
  · exact covered488
  · exact covered489
  · exact covered490
  · exact covered491
  · exact covered492
  · exact covered493
  · exact covered494
  · exact covered495

#print axioms covered488
#print axioms covered489
#print axioms covered490
#print axioms covered491
#print axioms covered492
#print axioms covered493
#print axioms covered494
#print axioms covered495

end ABG4.R42SlopeVerifiedRows.Block488
