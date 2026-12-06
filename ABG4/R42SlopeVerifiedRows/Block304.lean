module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block304

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered304 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 304 = true := by decide +kernel
theorem covered305 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 305 = true := by decide +kernel
theorem covered306 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 306 = true := by decide +kernel
theorem covered307 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 307 = true := by decide +kernel
theorem covered308 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 308 = true := by decide +kernel
theorem covered309 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 309 = true := by decide +kernel
theorem covered310 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 310 = true := by decide +kernel
theorem covered311 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 311 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (304+j) = true := by
  interval_cases j
  · exact covered304
  · exact covered305
  · exact covered306
  · exact covered307
  · exact covered308
  · exact covered309
  · exact covered310
  · exact covered311

#print axioms covered304
#print axioms covered305
#print axioms covered306
#print axioms covered307
#print axioms covered308
#print axioms covered309
#print axioms covered310
#print axioms covered311

end ABG4.R42SlopeVerifiedRows.Block304
