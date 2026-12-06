module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block072

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered72 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 72 = true := by decide +kernel
theorem covered73 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 73 = true := by decide +kernel
theorem covered74 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 74 = true := by decide +kernel
theorem covered75 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 75 = true := by decide +kernel
theorem covered76 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 76 = true := by decide +kernel
theorem covered77 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 77 = true := by decide +kernel
theorem covered78 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 78 = true := by decide +kernel
theorem covered79 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 79 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (72+j) = true := by
  interval_cases j
  · exact covered72
  · exact covered73
  · exact covered74
  · exact covered75
  · exact covered76
  · exact covered77
  · exact covered78
  · exact covered79

#print axioms covered72
#print axioms covered73
#print axioms covered74
#print axioms covered75
#print axioms covered76
#print axioms covered77
#print axioms covered78
#print axioms covered79

end ABG4.R42SlopeVerifiedRows.Block072
