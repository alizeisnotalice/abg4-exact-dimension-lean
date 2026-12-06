module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block384

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered384 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 384 = true := by decide +kernel
theorem covered385 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 385 = true := by decide +kernel
theorem covered386 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 386 = true := by decide +kernel
theorem covered387 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 387 = true := by decide +kernel
theorem covered388 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 388 = true := by decide +kernel
theorem covered389 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 389 = true := by decide +kernel
theorem covered390 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 390 = true := by decide +kernel
theorem covered391 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 391 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (384+j) = true := by
  interval_cases j
  · exact covered384
  · exact covered385
  · exact covered386
  · exact covered387
  · exact covered388
  · exact covered389
  · exact covered390
  · exact covered391

#print axioms covered384
#print axioms covered385
#print axioms covered386
#print axioms covered387
#print axioms covered388
#print axioms covered389
#print axioms covered390
#print axioms covered391

end ABG4.R42SlopeVerifiedRows.Block384
