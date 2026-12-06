module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block280

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered280 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 280 = true := by decide +kernel
theorem covered281 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 281 = true := by decide +kernel
theorem covered282 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 282 = true := by decide +kernel
theorem covered283 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 283 = true := by decide +kernel
theorem covered284 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 284 = true := by decide +kernel
theorem covered285 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 285 = true := by decide +kernel
theorem covered286 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 286 = true := by decide +kernel
theorem covered287 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 287 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (280+j) = true := by
  interval_cases j
  · exact covered280
  · exact covered281
  · exact covered282
  · exact covered283
  · exact covered284
  · exact covered285
  · exact covered286
  · exact covered287

#print axioms covered280
#print axioms covered281
#print axioms covered282
#print axioms covered283
#print axioms covered284
#print axioms covered285
#print axioms covered286
#print axioms covered287

end ABG4.R42SlopeVerifiedRows.Block280
