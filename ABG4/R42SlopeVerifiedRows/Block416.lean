module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block416

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered416 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 416 = true := by decide +kernel
theorem covered417 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 417 = true := by decide +kernel
theorem covered418 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 418 = true := by decide +kernel
theorem covered419 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 419 = true := by decide +kernel
theorem covered420 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 420 = true := by decide +kernel
theorem covered421 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 421 = true := by decide +kernel
theorem covered422 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 422 = true := by decide +kernel
theorem covered423 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 423 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (416+j) = true := by
  interval_cases j
  · exact covered416
  · exact covered417
  · exact covered418
  · exact covered419
  · exact covered420
  · exact covered421
  · exact covered422
  · exact covered423

#print axioms covered416
#print axioms covered417
#print axioms covered418
#print axioms covered419
#print axioms covered420
#print axioms covered421
#print axioms covered422
#print axioms covered423

end ABG4.R42SlopeVerifiedRows.Block416
