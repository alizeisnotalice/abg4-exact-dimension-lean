module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block080

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered80 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 80 = true := by decide +kernel
theorem covered81 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 81 = true := by decide +kernel
theorem covered82 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 82 = true := by decide +kernel
theorem covered83 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 83 = true := by decide +kernel
theorem covered84 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 84 = true := by decide +kernel
theorem covered85 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 85 = true := by decide +kernel
theorem covered86 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 86 = true := by decide +kernel
theorem covered87 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 87 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (80+j) = true := by
  interval_cases j
  · exact covered80
  · exact covered81
  · exact covered82
  · exact covered83
  · exact covered84
  · exact covered85
  · exact covered86
  · exact covered87

#print axioms covered80
#print axioms covered81
#print axioms covered82
#print axioms covered83
#print axioms covered84
#print axioms covered85
#print axioms covered86
#print axioms covered87

end ABG4.R42SlopeVerifiedRows.Block080
