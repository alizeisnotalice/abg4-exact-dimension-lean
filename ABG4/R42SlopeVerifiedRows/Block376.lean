module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block376

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered376 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 376 = true := by decide +kernel
theorem covered377 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 377 = true := by decide +kernel
theorem covered378 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 378 = true := by decide +kernel
theorem covered379 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 379 = true := by decide +kernel
theorem covered380 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 380 = true := by decide +kernel
theorem covered381 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 381 = true := by decide +kernel
theorem covered382 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 382 = true := by decide +kernel
theorem covered383 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 383 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (376+j) = true := by
  interval_cases j
  · exact covered376
  · exact covered377
  · exact covered378
  · exact covered379
  · exact covered380
  · exact covered381
  · exact covered382
  · exact covered383

#print axioms covered376
#print axioms covered377
#print axioms covered378
#print axioms covered379
#print axioms covered380
#print axioms covered381
#print axioms covered382
#print axioms covered383

end ABG4.R42SlopeVerifiedRows.Block376
