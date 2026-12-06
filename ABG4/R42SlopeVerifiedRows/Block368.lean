module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block368

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered368 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 368 = true := by decide +kernel
theorem covered369 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 369 = true := by decide +kernel
theorem covered370 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 370 = true := by decide +kernel
theorem covered371 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 371 = true := by decide +kernel
theorem covered372 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 372 = true := by decide +kernel
theorem covered373 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 373 = true := by decide +kernel
theorem covered374 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 374 = true := by decide +kernel
theorem covered375 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 375 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (368+j) = true := by
  interval_cases j
  · exact covered368
  · exact covered369
  · exact covered370
  · exact covered371
  · exact covered372
  · exact covered373
  · exact covered374
  · exact covered375

#print axioms covered368
#print axioms covered369
#print axioms covered370
#print axioms covered371
#print axioms covered372
#print axioms covered373
#print axioms covered374
#print axioms covered375

end ABG4.R42SlopeVerifiedRows.Block368
