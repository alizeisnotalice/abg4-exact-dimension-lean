module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block232

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered232 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 232 = true := by decide +kernel
theorem covered233 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 233 = true := by decide +kernel
theorem covered234 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 234 = true := by decide +kernel
theorem covered235 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 235 = true := by decide +kernel
theorem covered236 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 236 = true := by decide +kernel
theorem covered237 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 237 = true := by decide +kernel
theorem covered238 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 238 = true := by decide +kernel
theorem covered239 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 239 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (232+j) = true := by
  interval_cases j
  · exact covered232
  · exact covered233
  · exact covered234
  · exact covered235
  · exact covered236
  · exact covered237
  · exact covered238
  · exact covered239

#print axioms covered232
#print axioms covered233
#print axioms covered234
#print axioms covered235
#print axioms covered236
#print axioms covered237
#print axioms covered238
#print axioms covered239

end ABG4.R42SlopeVerifiedRows.Block232
