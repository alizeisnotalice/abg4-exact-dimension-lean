module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block352

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered352 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 352 = true := by decide +kernel
theorem covered353 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 353 = true := by decide +kernel
theorem covered354 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 354 = true := by decide +kernel
theorem covered355 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 355 = true := by decide +kernel
theorem covered356 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 356 = true := by decide +kernel
theorem covered357 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 357 = true := by decide +kernel
theorem covered358 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 358 = true := by decide +kernel
theorem covered359 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 359 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (352+j) = true := by
  interval_cases j
  · exact covered352
  · exact covered353
  · exact covered354
  · exact covered355
  · exact covered356
  · exact covered357
  · exact covered358
  · exact covered359

#print axioms covered352
#print axioms covered353
#print axioms covered354
#print axioms covered355
#print axioms covered356
#print axioms covered357
#print axioms covered358
#print axioms covered359

end ABG4.R42SlopeVerifiedRows.Block352
