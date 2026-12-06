module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block208

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered208 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 208 = true := by decide +kernel
theorem covered209 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 209 = true := by decide +kernel
theorem covered210 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 210 = true := by decide +kernel
theorem covered211 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 211 = true := by decide +kernel
theorem covered212 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 212 = true := by decide +kernel
theorem covered213 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 213 = true := by decide +kernel
theorem covered214 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 214 = true := by decide +kernel
theorem covered215 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 215 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (208+j) = true := by
  interval_cases j
  · exact covered208
  · exact covered209
  · exact covered210
  · exact covered211
  · exact covered212
  · exact covered213
  · exact covered214
  · exact covered215

#print axioms covered208
#print axioms covered209
#print axioms covered210
#print axioms covered211
#print axioms covered212
#print axioms covered213
#print axioms covered214
#print axioms covered215

end ABG4.R42SlopeVerifiedRows.Block208
