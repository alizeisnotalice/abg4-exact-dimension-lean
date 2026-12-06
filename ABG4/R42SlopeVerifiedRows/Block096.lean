module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block096

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered96 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 96 = true := by decide +kernel
theorem covered97 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 97 = true := by decide +kernel
theorem covered98 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 98 = true := by decide +kernel
theorem covered99 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 99 = true := by decide +kernel
theorem covered100 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 100 = true := by decide +kernel
theorem covered101 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 101 = true := by decide +kernel
theorem covered102 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 102 = true := by decide +kernel
theorem covered103 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 103 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (96+j) = true := by
  interval_cases j
  · exact covered96
  · exact covered97
  · exact covered98
  · exact covered99
  · exact covered100
  · exact covered101
  · exact covered102
  · exact covered103

#print axioms covered96
#print axioms covered97
#print axioms covered98
#print axioms covered99
#print axioms covered100
#print axioms covered101
#print axioms covered102
#print axioms covered103

end ABG4.R42SlopeVerifiedRows.Block096
