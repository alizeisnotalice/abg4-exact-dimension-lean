module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block440

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered440 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 440 = true := by decide +kernel
theorem covered441 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 441 = true := by decide +kernel
theorem covered442 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 442 = true := by decide +kernel
theorem covered443 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 443 = true := by decide +kernel
theorem covered444 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 444 = true := by decide +kernel
theorem covered445 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 445 = true := by decide +kernel
theorem covered446 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 446 = true := by decide +kernel
theorem covered447 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 447 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (440+j) = true := by
  interval_cases j
  · exact covered440
  · exact covered441
  · exact covered442
  · exact covered443
  · exact covered444
  · exact covered445
  · exact covered446
  · exact covered447

#print axioms covered440
#print axioms covered441
#print axioms covered442
#print axioms covered443
#print axioms covered444
#print axioms covered445
#print axioms covered446
#print axioms covered447

end ABG4.R42SlopeVerifiedRows.Block440
