module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block296

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered296 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 296 = true := by decide +kernel
theorem covered297 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 297 = true := by decide +kernel
theorem covered298 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 298 = true := by decide +kernel
theorem covered299 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 299 = true := by decide +kernel
theorem covered300 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 300 = true := by decide +kernel
theorem covered301 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 301 = true := by decide +kernel
theorem covered302 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 302 = true := by decide +kernel
theorem covered303 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 303 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (296+j) = true := by
  interval_cases j
  · exact covered296
  · exact covered297
  · exact covered298
  · exact covered299
  · exact covered300
  · exact covered301
  · exact covered302
  · exact covered303

#print axioms covered296
#print axioms covered297
#print axioms covered298
#print axioms covered299
#print axioms covered300
#print axioms covered301
#print axioms covered302
#print axioms covered303

end ABG4.R42SlopeVerifiedRows.Block296
