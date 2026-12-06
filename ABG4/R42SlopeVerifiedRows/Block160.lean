module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block160

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered160 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 160 = true := by decide +kernel
theorem covered161 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 161 = true := by decide +kernel
theorem covered162 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 162 = true := by decide +kernel
theorem covered163 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 163 = true := by decide +kernel
theorem covered164 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 164 = true := by decide +kernel
theorem covered165 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 165 = true := by decide +kernel
theorem covered166 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 166 = true := by decide +kernel
theorem covered167 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 167 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (160+j) = true := by
  interval_cases j
  · exact covered160
  · exact covered161
  · exact covered162
  · exact covered163
  · exact covered164
  · exact covered165
  · exact covered166
  · exact covered167

#print axioms covered160
#print axioms covered161
#print axioms covered162
#print axioms covered163
#print axioms covered164
#print axioms covered165
#print axioms covered166
#print axioms covered167

end ABG4.R42SlopeVerifiedRows.Block160
