module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block344

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered344 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 344 = true := by decide +kernel
theorem covered345 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 345 = true := by decide +kernel
theorem covered346 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 346 = true := by decide +kernel
theorem covered347 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 347 = true := by decide +kernel
theorem covered348 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 348 = true := by decide +kernel
theorem covered349 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 349 = true := by decide +kernel
theorem covered350 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 350 = true := by decide +kernel
theorem covered351 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 351 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (344+j) = true := by
  interval_cases j
  · exact covered344
  · exact covered345
  · exact covered346
  · exact covered347
  · exact covered348
  · exact covered349
  · exact covered350
  · exact covered351

#print axioms covered344
#print axioms covered345
#print axioms covered346
#print axioms covered347
#print axioms covered348
#print axioms covered349
#print axioms covered350
#print axioms covered351

end ABG4.R42SlopeVerifiedRows.Block344
