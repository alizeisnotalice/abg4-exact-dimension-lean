module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block128

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered128 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 128 = true := by decide +kernel
theorem covered129 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 129 = true := by decide +kernel
theorem covered130 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 130 = true := by decide +kernel
theorem covered131 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 131 = true := by decide +kernel
theorem covered132 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 132 = true := by decide +kernel
theorem covered133 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 133 = true := by decide +kernel
theorem covered134 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 134 = true := by decide +kernel
theorem covered135 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 135 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (128+j) = true := by
  interval_cases j
  · exact covered128
  · exact covered129
  · exact covered130
  · exact covered131
  · exact covered132
  · exact covered133
  · exact covered134
  · exact covered135

#print axioms covered128
#print axioms covered129
#print axioms covered130
#print axioms covered131
#print axioms covered132
#print axioms covered133
#print axioms covered134
#print axioms covered135

end ABG4.R42SlopeVerifiedRows.Block128
