module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block424

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered424 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 424 = true := by decide +kernel
theorem covered425 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 425 = true := by decide +kernel
theorem covered426 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 426 = true := by decide +kernel
theorem covered427 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 427 = true := by decide +kernel
theorem covered428 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 428 = true := by decide +kernel
theorem covered429 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 429 = true := by decide +kernel
theorem covered430 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 430 = true := by decide +kernel
theorem covered431 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 431 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (424+j) = true := by
  interval_cases j
  · exact covered424
  · exact covered425
  · exact covered426
  · exact covered427
  · exact covered428
  · exact covered429
  · exact covered430
  · exact covered431

#print axioms covered424
#print axioms covered425
#print axioms covered426
#print axioms covered427
#print axioms covered428
#print axioms covered429
#print axioms covered430
#print axioms covered431

end ABG4.R42SlopeVerifiedRows.Block424
