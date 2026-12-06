module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block224

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered224 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 224 = true := by decide +kernel
theorem covered225 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 225 = true := by decide +kernel
theorem covered226 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 226 = true := by decide +kernel
theorem covered227 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 227 = true := by decide +kernel
theorem covered228 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 228 = true := by decide +kernel
theorem covered229 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 229 = true := by decide +kernel
theorem covered230 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 230 = true := by decide +kernel
theorem covered231 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 231 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (224+j) = true := by
  interval_cases j
  · exact covered224
  · exact covered225
  · exact covered226
  · exact covered227
  · exact covered228
  · exact covered229
  · exact covered230
  · exact covered231

#print axioms covered224
#print axioms covered225
#print axioms covered226
#print axioms covered227
#print axioms covered228
#print axioms covered229
#print axioms covered230
#print axioms covered231

end ABG4.R42SlopeVerifiedRows.Block224
