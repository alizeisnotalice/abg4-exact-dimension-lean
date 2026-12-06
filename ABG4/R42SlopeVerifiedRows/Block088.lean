module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block088

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered88 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 88 = true := by decide +kernel
theorem covered89 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 89 = true := by decide +kernel
theorem covered90 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 90 = true := by decide +kernel
theorem covered91 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 91 = true := by decide +kernel
theorem covered92 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 92 = true := by decide +kernel
theorem covered93 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 93 = true := by decide +kernel
theorem covered94 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 94 = true := by decide +kernel
theorem covered95 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 95 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (88+j) = true := by
  interval_cases j
  · exact covered88
  · exact covered89
  · exact covered90
  · exact covered91
  · exact covered92
  · exact covered93
  · exact covered94
  · exact covered95

#print axioms covered88
#print axioms covered89
#print axioms covered90
#print axioms covered91
#print axioms covered92
#print axioms covered93
#print axioms covered94
#print axioms covered95

end ABG4.R42SlopeVerifiedRows.Block088
