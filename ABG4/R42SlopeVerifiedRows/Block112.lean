module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block112

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered112 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 112 = true := by decide +kernel
theorem covered113 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 113 = true := by decide +kernel
theorem covered114 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 114 = true := by decide +kernel
theorem covered115 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 115 = true := by decide +kernel
theorem covered116 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 116 = true := by decide +kernel
theorem covered117 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 117 = true := by decide +kernel
theorem covered118 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 118 = true := by decide +kernel
theorem covered119 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 119 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (112+j) = true := by
  interval_cases j
  · exact covered112
  · exact covered113
  · exact covered114
  · exact covered115
  · exact covered116
  · exact covered117
  · exact covered118
  · exact covered119

#print axioms covered112
#print axioms covered113
#print axioms covered114
#print axioms covered115
#print axioms covered116
#print axioms covered117
#print axioms covered118
#print axioms covered119

end ABG4.R42SlopeVerifiedRows.Block112
