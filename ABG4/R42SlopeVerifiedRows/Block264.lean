module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block264

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered264 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 264 = true := by decide +kernel
theorem covered265 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 265 = true := by decide +kernel
theorem covered266 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 266 = true := by decide +kernel
theorem covered267 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 267 = true := by decide +kernel
theorem covered268 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 268 = true := by decide +kernel
theorem covered269 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 269 = true := by decide +kernel
theorem covered270 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 270 = true := by decide +kernel
theorem covered271 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 271 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (264+j) = true := by
  interval_cases j
  · exact covered264
  · exact covered265
  · exact covered266
  · exact covered267
  · exact covered268
  · exact covered269
  · exact covered270
  · exact covered271

#print axioms covered264
#print axioms covered265
#print axioms covered266
#print axioms covered267
#print axioms covered268
#print axioms covered269
#print axioms covered270
#print axioms covered271

end ABG4.R42SlopeVerifiedRows.Block264
