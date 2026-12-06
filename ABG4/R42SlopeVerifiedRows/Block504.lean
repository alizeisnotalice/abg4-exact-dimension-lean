module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block504

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered504 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 504 = true := by decide +kernel
theorem covered505 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 505 = true := by decide +kernel
theorem covered506 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 506 = true := by decide +kernel
theorem covered507 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 507 = true := by decide +kernel
theorem covered508 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 508 = true := by decide +kernel
theorem covered509 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 509 = true := by decide +kernel
theorem covered510 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 510 = true := by decide +kernel
theorem covered511 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 511 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (504+j) = true := by
  interval_cases j
  · exact covered504
  · exact covered505
  · exact covered506
  · exact covered507
  · exact covered508
  · exact covered509
  · exact covered510
  · exact covered511

#print axioms covered504
#print axioms covered505
#print axioms covered506
#print axioms covered507
#print axioms covered508
#print axioms covered509
#print axioms covered510
#print axioms covered511

end ABG4.R42SlopeVerifiedRows.Block504
