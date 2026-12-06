module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block320

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered320 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 320 = true := by decide +kernel
theorem covered321 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 321 = true := by decide +kernel
theorem covered322 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 322 = true := by decide +kernel
theorem covered323 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 323 = true := by decide +kernel
theorem covered324 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 324 = true := by decide +kernel
theorem covered325 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 325 = true := by decide +kernel
theorem covered326 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 326 = true := by decide +kernel
theorem covered327 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 327 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (320+j) = true := by
  interval_cases j
  · exact covered320
  · exact covered321
  · exact covered322
  · exact covered323
  · exact covered324
  · exact covered325
  · exact covered326
  · exact covered327

#print axioms covered320
#print axioms covered321
#print axioms covered322
#print axioms covered323
#print axioms covered324
#print axioms covered325
#print axioms covered326
#print axioms covered327

end ABG4.R42SlopeVerifiedRows.Block320
