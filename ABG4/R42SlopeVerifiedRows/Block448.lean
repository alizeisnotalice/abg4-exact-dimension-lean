module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block448

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered448 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 448 = true := by decide +kernel
theorem covered449 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 449 = true := by decide +kernel
theorem covered450 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 450 = true := by decide +kernel
theorem covered451 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 451 = true := by decide +kernel
theorem covered452 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 452 = true := by decide +kernel
theorem covered453 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 453 = true := by decide +kernel
theorem covered454 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 454 = true := by decide +kernel
theorem covered455 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 455 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (448+j) = true := by
  interval_cases j
  · exact covered448
  · exact covered449
  · exact covered450
  · exact covered451
  · exact covered452
  · exact covered453
  · exact covered454
  · exact covered455

#print axioms covered448
#print axioms covered449
#print axioms covered450
#print axioms covered451
#print axioms covered452
#print axioms covered453
#print axioms covered454
#print axioms covered455

end ABG4.R42SlopeVerifiedRows.Block448
