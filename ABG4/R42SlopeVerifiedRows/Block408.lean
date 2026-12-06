module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block408

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered408 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 408 = true := by decide +kernel
theorem covered409 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 409 = true := by decide +kernel
theorem covered410 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 410 = true := by decide +kernel
theorem covered411 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 411 = true := by decide +kernel
theorem covered412 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 412 = true := by decide +kernel
theorem covered413 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 413 = true := by decide +kernel
theorem covered414 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 414 = true := by decide +kernel
theorem covered415 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 415 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (408+j) = true := by
  interval_cases j
  · exact covered408
  · exact covered409
  · exact covered410
  · exact covered411
  · exact covered412
  · exact covered413
  · exact covered414
  · exact covered415

#print axioms covered408
#print axioms covered409
#print axioms covered410
#print axioms covered411
#print axioms covered412
#print axioms covered413
#print axioms covered414
#print axioms covered415

end ABG4.R42SlopeVerifiedRows.Block408
