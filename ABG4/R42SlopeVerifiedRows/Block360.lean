module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block360

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered360 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 360 = true := by decide +kernel
theorem covered361 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 361 = true := by decide +kernel
theorem covered362 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 362 = true := by decide +kernel
theorem covered363 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 363 = true := by decide +kernel
theorem covered364 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 364 = true := by decide +kernel
theorem covered365 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 365 = true := by decide +kernel
theorem covered366 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 366 = true := by decide +kernel
theorem covered367 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 367 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (360+j) = true := by
  interval_cases j
  · exact covered360
  · exact covered361
  · exact covered362
  · exact covered363
  · exact covered364
  · exact covered365
  · exact covered366
  · exact covered367

#print axioms covered360
#print axioms covered361
#print axioms covered362
#print axioms covered363
#print axioms covered364
#print axioms covered365
#print axioms covered366
#print axioms covered367

end ABG4.R42SlopeVerifiedRows.Block360
