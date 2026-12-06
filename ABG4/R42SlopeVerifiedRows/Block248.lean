module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block248

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered248 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 248 = true := by decide +kernel
theorem covered249 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 249 = true := by decide +kernel
theorem covered250 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 250 = true := by decide +kernel
theorem covered251 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 251 = true := by decide +kernel
theorem covered252 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 252 = true := by decide +kernel
theorem covered253 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 253 = true := by decide +kernel
theorem covered254 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 254 = true := by decide +kernel
theorem covered255 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 255 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (248+j) = true := by
  interval_cases j
  · exact covered248
  · exact covered249
  · exact covered250
  · exact covered251
  · exact covered252
  · exact covered253
  · exact covered254
  · exact covered255

#print axioms covered248
#print axioms covered249
#print axioms covered250
#print axioms covered251
#print axioms covered252
#print axioms covered253
#print axioms covered254
#print axioms covered255

end ABG4.R42SlopeVerifiedRows.Block248
