module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block328

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered328 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 328 = true := by decide +kernel
theorem covered329 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 329 = true := by decide +kernel
theorem covered330 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 330 = true := by decide +kernel
theorem covered331 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 331 = true := by decide +kernel
theorem covered332 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 332 = true := by decide +kernel
theorem covered333 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 333 = true := by decide +kernel
theorem covered334 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 334 = true := by decide +kernel
theorem covered335 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 335 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (328+j) = true := by
  interval_cases j
  · exact covered328
  · exact covered329
  · exact covered330
  · exact covered331
  · exact covered332
  · exact covered333
  · exact covered334
  · exact covered335

#print axioms covered328
#print axioms covered329
#print axioms covered330
#print axioms covered331
#print axioms covered332
#print axioms covered333
#print axioms covered334
#print axioms covered335

end ABG4.R42SlopeVerifiedRows.Block328
