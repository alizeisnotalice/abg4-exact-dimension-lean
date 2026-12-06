module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block120

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered120 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 120 = true := by decide +kernel
theorem covered121 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 121 = true := by decide +kernel
theorem covered122 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 122 = true := by decide +kernel
theorem covered123 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 123 = true := by decide +kernel
theorem covered124 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 124 = true := by decide +kernel
theorem covered125 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 125 = true := by decide +kernel
theorem covered126 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 126 = true := by decide +kernel
theorem covered127 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 127 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (120+j) = true := by
  interval_cases j
  · exact covered120
  · exact covered121
  · exact covered122
  · exact covered123
  · exact covered124
  · exact covered125
  · exact covered126
  · exact covered127

#print axioms covered120
#print axioms covered121
#print axioms covered122
#print axioms covered123
#print axioms covered124
#print axioms covered125
#print axioms covered126
#print axioms covered127

end ABG4.R42SlopeVerifiedRows.Block120
