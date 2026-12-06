module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block000

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered0 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 0 = true := by decide +kernel
theorem covered1 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 1 = true := by decide +kernel
theorem covered2 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 2 = true := by decide +kernel
theorem covered3 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 3 = true := by decide +kernel
theorem covered4 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 4 = true := by decide +kernel
theorem covered5 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 5 = true := by decide +kernel
theorem covered6 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 6 = true := by decide +kernel
theorem covered7 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 7 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (0+j) = true := by
  interval_cases j
  · exact covered0
  · exact covered1
  · exact covered2
  · exact covered3
  · exact covered4
  · exact covered5
  · exact covered6
  · exact covered7

#print axioms covered0
#print axioms covered1
#print axioms covered2
#print axioms covered3
#print axioms covered4
#print axioms covered5
#print axioms covered6
#print axioms covered7

end ABG4.R42SlopeVerifiedRows.Block000
