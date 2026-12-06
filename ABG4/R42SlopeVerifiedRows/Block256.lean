module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block256

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered256 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 256 = true := by decide +kernel
theorem covered257 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 257 = true := by decide +kernel
theorem covered258 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 258 = true := by decide +kernel
theorem covered259 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 259 = true := by decide +kernel
theorem covered260 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 260 = true := by decide +kernel
theorem covered261 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 261 = true := by decide +kernel
theorem covered262 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 262 = true := by decide +kernel
theorem covered263 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 263 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (256+j) = true := by
  interval_cases j
  · exact covered256
  · exact covered257
  · exact covered258
  · exact covered259
  · exact covered260
  · exact covered261
  · exact covered262
  · exact covered263

#print axioms covered256
#print axioms covered257
#print axioms covered258
#print axioms covered259
#print axioms covered260
#print axioms covered261
#print axioms covered262
#print axioms covered263

end ABG4.R42SlopeVerifiedRows.Block256
