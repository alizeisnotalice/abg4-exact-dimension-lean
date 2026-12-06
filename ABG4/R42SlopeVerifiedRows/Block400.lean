module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block400

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered400 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 400 = true := by decide +kernel
theorem covered401 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 401 = true := by decide +kernel
theorem covered402 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 402 = true := by decide +kernel
theorem covered403 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 403 = true := by decide +kernel
theorem covered404 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 404 = true := by decide +kernel
theorem covered405 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 405 = true := by decide +kernel
theorem covered406 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 406 = true := by decide +kernel
theorem covered407 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 407 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (400+j) = true := by
  interval_cases j
  · exact covered400
  · exact covered401
  · exact covered402
  · exact covered403
  · exact covered404
  · exact covered405
  · exact covered406
  · exact covered407

#print axioms covered400
#print axioms covered401
#print axioms covered402
#print axioms covered403
#print axioms covered404
#print axioms covered405
#print axioms covered406
#print axioms covered407

end ABG4.R42SlopeVerifiedRows.Block400
