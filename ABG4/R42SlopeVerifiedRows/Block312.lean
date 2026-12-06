module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block312

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered312 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 312 = true := by decide +kernel
theorem covered313 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 313 = true := by decide +kernel
theorem covered314 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 314 = true := by decide +kernel
theorem covered315 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 315 = true := by decide +kernel
theorem covered316 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 316 = true := by decide +kernel
theorem covered317 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 317 = true := by decide +kernel
theorem covered318 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 318 = true := by decide +kernel
theorem covered319 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 319 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (312+j) = true := by
  interval_cases j
  · exact covered312
  · exact covered313
  · exact covered314
  · exact covered315
  · exact covered316
  · exact covered317
  · exact covered318
  · exact covered319

#print axioms covered312
#print axioms covered313
#print axioms covered314
#print axioms covered315
#print axioms covered316
#print axioms covered317
#print axioms covered318
#print axioms covered319

end ABG4.R42SlopeVerifiedRows.Block312
