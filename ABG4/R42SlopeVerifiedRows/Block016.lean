module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block016

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered16 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 16 = true := by decide +kernel
theorem covered17 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 17 = true := by decide +kernel
theorem covered18 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 18 = true := by decide +kernel
theorem covered19 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 19 = true := by decide +kernel
theorem covered20 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 20 = true := by decide +kernel
theorem covered21 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 21 = true := by decide +kernel
theorem covered22 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 22 = true := by decide +kernel
theorem covered23 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 23 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (16+j) = true := by
  interval_cases j
  · exact covered16
  · exact covered17
  · exact covered18
  · exact covered19
  · exact covered20
  · exact covered21
  · exact covered22
  · exact covered23

#print axioms covered16
#print axioms covered17
#print axioms covered18
#print axioms covered19
#print axioms covered20
#print axioms covered21
#print axioms covered22
#print axioms covered23

end ABG4.R42SlopeVerifiedRows.Block016
