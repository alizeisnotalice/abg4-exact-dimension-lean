module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block288

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered288 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 288 = true := by decide +kernel
theorem covered289 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 289 = true := by decide +kernel
theorem covered290 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 290 = true := by decide +kernel
theorem covered291 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 291 = true := by decide +kernel
theorem covered292 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 292 = true := by decide +kernel
theorem covered293 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 293 = true := by decide +kernel
theorem covered294 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 294 = true := by decide +kernel
theorem covered295 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 295 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (288+j) = true := by
  interval_cases j
  · exact covered288
  · exact covered289
  · exact covered290
  · exact covered291
  · exact covered292
  · exact covered293
  · exact covered294
  · exact covered295

#print axioms covered288
#print axioms covered289
#print axioms covered290
#print axioms covered291
#print axioms covered292
#print axioms covered293
#print axioms covered294
#print axioms covered295

end ABG4.R42SlopeVerifiedRows.Block288
