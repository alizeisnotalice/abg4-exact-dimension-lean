module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block216

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered216 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 216 = true := by decide +kernel
theorem covered217 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 217 = true := by decide +kernel
theorem covered218 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 218 = true := by decide +kernel
theorem covered219 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 219 = true := by decide +kernel
theorem covered220 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 220 = true := by decide +kernel
theorem covered221 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 221 = true := by decide +kernel
theorem covered222 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 222 = true := by decide +kernel
theorem covered223 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 223 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (216+j) = true := by
  interval_cases j
  · exact covered216
  · exact covered217
  · exact covered218
  · exact covered219
  · exact covered220
  · exact covered221
  · exact covered222
  · exact covered223

#print axioms covered216
#print axioms covered217
#print axioms covered218
#print axioms covered219
#print axioms covered220
#print axioms covered221
#print axioms covered222
#print axioms covered223

end ABG4.R42SlopeVerifiedRows.Block216
