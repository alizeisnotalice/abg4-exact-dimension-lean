module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block176

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered176 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 176 = true := by decide +kernel
theorem covered177 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 177 = true := by decide +kernel
theorem covered178 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 178 = true := by decide +kernel
theorem covered179 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 179 = true := by decide +kernel
theorem covered180 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 180 = true := by decide +kernel
theorem covered181 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 181 = true := by decide +kernel
theorem covered182 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 182 = true := by decide +kernel
theorem covered183 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 183 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (176+j) = true := by
  interval_cases j
  · exact covered176
  · exact covered177
  · exact covered178
  · exact covered179
  · exact covered180
  · exact covered181
  · exact covered182
  · exact covered183

#print axioms covered176
#print axioms covered177
#print axioms covered178
#print axioms covered179
#print axioms covered180
#print axioms covered181
#print axioms covered182
#print axioms covered183

end ABG4.R42SlopeVerifiedRows.Block176
