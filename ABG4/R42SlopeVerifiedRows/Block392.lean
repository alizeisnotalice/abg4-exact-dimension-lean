module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block392

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered392 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 392 = true := by decide +kernel
theorem covered393 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 393 = true := by decide +kernel
theorem covered394 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 394 = true := by decide +kernel
theorem covered395 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 395 = true := by decide +kernel
theorem covered396 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 396 = true := by decide +kernel
theorem covered397 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 397 = true := by decide +kernel
theorem covered398 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 398 = true := by decide +kernel
theorem covered399 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 399 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (392+j) = true := by
  interval_cases j
  · exact covered392
  · exact covered393
  · exact covered394
  · exact covered395
  · exact covered396
  · exact covered397
  · exact covered398
  · exact covered399

#print axioms covered392
#print axioms covered393
#print axioms covered394
#print axioms covered395
#print axioms covered396
#print axioms covered397
#print axioms covered398
#print axioms covered399

end ABG4.R42SlopeVerifiedRows.Block392
