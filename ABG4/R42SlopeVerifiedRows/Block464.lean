module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block464

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered464 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 464 = true := by decide +kernel
theorem covered465 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 465 = true := by decide +kernel
theorem covered466 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 466 = true := by decide +kernel
theorem covered467 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 467 = true := by decide +kernel
theorem covered468 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 468 = true := by decide +kernel
theorem covered469 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 469 = true := by decide +kernel
theorem covered470 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 470 = true := by decide +kernel
theorem covered471 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 471 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (464+j) = true := by
  interval_cases j
  · exact covered464
  · exact covered465
  · exact covered466
  · exact covered467
  · exact covered468
  · exact covered469
  · exact covered470
  · exact covered471

#print axioms covered464
#print axioms covered465
#print axioms covered466
#print axioms covered467
#print axioms covered468
#print axioms covered469
#print axioms covered470
#print axioms covered471

end ABG4.R42SlopeVerifiedRows.Block464
