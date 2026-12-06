module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block024

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered24 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 24 = true := by decide +kernel
theorem covered25 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 25 = true := by decide +kernel
theorem covered26 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 26 = true := by decide +kernel
theorem covered27 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 27 = true := by decide +kernel
theorem covered28 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 28 = true := by decide +kernel
theorem covered29 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 29 = true := by decide +kernel
theorem covered30 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 30 = true := by decide +kernel
theorem covered31 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 31 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (24+j) = true := by
  interval_cases j
  · exact covered24
  · exact covered25
  · exact covered26
  · exact covered27
  · exact covered28
  · exact covered29
  · exact covered30
  · exact covered31

#print axioms covered24
#print axioms covered25
#print axioms covered26
#print axioms covered27
#print axioms covered28
#print axioms covered29
#print axioms covered30
#print axioms covered31

end ABG4.R42SlopeVerifiedRows.Block024
