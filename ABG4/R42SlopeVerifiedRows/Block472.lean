module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block472

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered472 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 472 = true := by decide +kernel
theorem covered473 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 473 = true := by decide +kernel
theorem covered474 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 474 = true := by decide +kernel
theorem covered475 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 475 = true := by decide +kernel
theorem covered476 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 476 = true := by decide +kernel
theorem covered477 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 477 = true := by decide +kernel
theorem covered478 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 478 = true := by decide +kernel
theorem covered479 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 479 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (472+j) = true := by
  interval_cases j
  · exact covered472
  · exact covered473
  · exact covered474
  · exact covered475
  · exact covered476
  · exact covered477
  · exact covered478
  · exact covered479

#print axioms covered472
#print axioms covered473
#print axioms covered474
#print axioms covered475
#print axioms covered476
#print axioms covered477
#print axioms covered478
#print axioms covered479

end ABG4.R42SlopeVerifiedRows.Block472
