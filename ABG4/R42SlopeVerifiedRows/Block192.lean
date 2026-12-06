module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block192

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered192 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 192 = true := by decide +kernel
theorem covered193 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 193 = true := by decide +kernel
theorem covered194 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 194 = true := by decide +kernel
theorem covered195 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 195 = true := by decide +kernel
theorem covered196 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 196 = true := by decide +kernel
theorem covered197 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 197 = true := by decide +kernel
theorem covered198 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 198 = true := by decide +kernel
theorem covered199 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 199 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (192+j) = true := by
  interval_cases j
  · exact covered192
  · exact covered193
  · exact covered194
  · exact covered195
  · exact covered196
  · exact covered197
  · exact covered198
  · exact covered199

#print axioms covered192
#print axioms covered193
#print axioms covered194
#print axioms covered195
#print axioms covered196
#print axioms covered197
#print axioms covered198
#print axioms covered199

end ABG4.R42SlopeVerifiedRows.Block192
