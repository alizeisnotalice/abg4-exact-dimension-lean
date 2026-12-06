module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block432

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered432 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 432 = true := by decide +kernel
theorem covered433 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 433 = true := by decide +kernel
theorem covered434 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 434 = true := by decide +kernel
theorem covered435 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 435 = true := by decide +kernel
theorem covered436 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 436 = true := by decide +kernel
theorem covered437 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 437 = true := by decide +kernel
theorem covered438 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 438 = true := by decide +kernel
theorem covered439 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 439 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (432+j) = true := by
  interval_cases j
  · exact covered432
  · exact covered433
  · exact covered434
  · exact covered435
  · exact covered436
  · exact covered437
  · exact covered438
  · exact covered439

#print axioms covered432
#print axioms covered433
#print axioms covered434
#print axioms covered435
#print axioms covered436
#print axioms covered437
#print axioms covered438
#print axioms covered439

end ABG4.R42SlopeVerifiedRows.Block432
