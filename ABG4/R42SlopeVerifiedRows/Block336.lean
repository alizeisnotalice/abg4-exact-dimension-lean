module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block336

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered336 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 336 = true := by decide +kernel
theorem covered337 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 337 = true := by decide +kernel
theorem covered338 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 338 = true := by decide +kernel
theorem covered339 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 339 = true := by decide +kernel
theorem covered340 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 340 = true := by decide +kernel
theorem covered341 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 341 = true := by decide +kernel
theorem covered342 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 342 = true := by decide +kernel
theorem covered343 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 343 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (336+j) = true := by
  interval_cases j
  · exact covered336
  · exact covered337
  · exact covered338
  · exact covered339
  · exact covered340
  · exact covered341
  · exact covered342
  · exact covered343

#print axioms covered336
#print axioms covered337
#print axioms covered338
#print axioms covered339
#print axioms covered340
#print axioms covered341
#print axioms covered342
#print axioms covered343

end ABG4.R42SlopeVerifiedRows.Block336
