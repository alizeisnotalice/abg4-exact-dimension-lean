module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block104

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered104 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 104 = true := by decide +kernel
theorem covered105 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 105 = true := by decide +kernel
theorem covered106 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 106 = true := by decide +kernel
theorem covered107 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 107 = true := by decide +kernel
theorem covered108 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 108 = true := by decide +kernel
theorem covered109 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 109 = true := by decide +kernel
theorem covered110 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 110 = true := by decide +kernel
theorem covered111 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 111 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (104+j) = true := by
  interval_cases j
  · exact covered104
  · exact covered105
  · exact covered106
  · exact covered107
  · exact covered108
  · exact covered109
  · exact covered110
  · exact covered111

#print axioms covered104
#print axioms covered105
#print axioms covered106
#print axioms covered107
#print axioms covered108
#print axioms covered109
#print axioms covered110
#print axioms covered111

end ABG4.R42SlopeVerifiedRows.Block104
