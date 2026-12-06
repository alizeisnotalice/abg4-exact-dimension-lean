module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block496

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered496 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 496 = true := by decide +kernel
theorem covered497 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 497 = true := by decide +kernel
theorem covered498 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 498 = true := by decide +kernel
theorem covered499 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 499 = true := by decide +kernel
theorem covered500 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 500 = true := by decide +kernel
theorem covered501 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 501 = true := by decide +kernel
theorem covered502 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 502 = true := by decide +kernel
theorem covered503 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 503 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (496+j) = true := by
  interval_cases j
  · exact covered496
  · exact covered497
  · exact covered498
  · exact covered499
  · exact covered500
  · exact covered501
  · exact covered502
  · exact covered503

#print axioms covered496
#print axioms covered497
#print axioms covered498
#print axioms covered499
#print axioms covered500
#print axioms covered501
#print axioms covered502
#print axioms covered503

end ABG4.R42SlopeVerifiedRows.Block496
