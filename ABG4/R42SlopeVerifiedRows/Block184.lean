module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block184

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered184 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 184 = true := by decide +kernel
theorem covered185 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 185 = true := by decide +kernel
theorem covered186 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 186 = true := by decide +kernel
theorem covered187 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 187 = true := by decide +kernel
theorem covered188 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 188 = true := by decide +kernel
theorem covered189 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 189 = true := by decide +kernel
theorem covered190 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 190 = true := by decide +kernel
theorem covered191 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 191 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (184+j) = true := by
  interval_cases j
  · exact covered184
  · exact covered185
  · exact covered186
  · exact covered187
  · exact covered188
  · exact covered189
  · exact covered190
  · exact covered191

#print axioms covered184
#print axioms covered185
#print axioms covered186
#print axioms covered187
#print axioms covered188
#print axioms covered189
#print axioms covered190
#print axioms covered191

end ABG4.R42SlopeVerifiedRows.Block184
