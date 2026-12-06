module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block056

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered56 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 56 = true := by decide +kernel
theorem covered57 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 57 = true := by decide +kernel
theorem covered58 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 58 = true := by decide +kernel
theorem covered59 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 59 = true := by decide +kernel
theorem covered60 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 60 = true := by decide +kernel
theorem covered61 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 61 = true := by decide +kernel
theorem covered62 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 62 = true := by decide +kernel
theorem covered63 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 63 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (56+j) = true := by
  interval_cases j
  · exact covered56
  · exact covered57
  · exact covered58
  · exact covered59
  · exact covered60
  · exact covered61
  · exact covered62
  · exact covered63

#print axioms covered56
#print axioms covered57
#print axioms covered58
#print axioms covered59
#print axioms covered60
#print axioms covered61
#print axioms covered62
#print axioms covered63

end ABG4.R42SlopeVerifiedRows.Block056
