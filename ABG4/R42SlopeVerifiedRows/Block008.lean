module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block008

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered8 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 8 = true := by decide +kernel
theorem covered9 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 9 = true := by decide +kernel
theorem covered10 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 10 = true := by decide +kernel
theorem covered11 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 11 = true := by decide +kernel
theorem covered12 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 12 = true := by decide +kernel
theorem covered13 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 13 = true := by decide +kernel
theorem covered14 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 14 = true := by decide +kernel
theorem covered15 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 15 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (8+j) = true := by
  interval_cases j
  · exact covered8
  · exact covered9
  · exact covered10
  · exact covered11
  · exact covered12
  · exact covered13
  · exact covered14
  · exact covered15

#print axioms covered8
#print axioms covered9
#print axioms covered10
#print axioms covered11
#print axioms covered12
#print axioms covered13
#print axioms covered14
#print axioms covered15

end ABG4.R42SlopeVerifiedRows.Block008
