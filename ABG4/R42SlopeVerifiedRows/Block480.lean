module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block480

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered480 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 480 = true := by decide +kernel
theorem covered481 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 481 = true := by decide +kernel
theorem covered482 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 482 = true := by decide +kernel
theorem covered483 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 483 = true := by decide +kernel
theorem covered484 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 484 = true := by decide +kernel
theorem covered485 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 485 = true := by decide +kernel
theorem covered486 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 486 = true := by decide +kernel
theorem covered487 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 487 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (480+j) = true := by
  interval_cases j
  · exact covered480
  · exact covered481
  · exact covered482
  · exact covered483
  · exact covered484
  · exact covered485
  · exact covered486
  · exact covered487

#print axioms covered480
#print axioms covered481
#print axioms covered482
#print axioms covered483
#print axioms covered484
#print axioms covered485
#print axioms covered486
#print axioms covered487

end ABG4.R42SlopeVerifiedRows.Block480
