module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block064

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered64 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 64 = true := by decide +kernel
theorem covered65 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 65 = true := by decide +kernel
theorem covered66 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 66 = true := by decide +kernel
theorem covered67 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 67 = true := by decide +kernel
theorem covered68 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 68 = true := by decide +kernel
theorem covered69 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 69 = true := by decide +kernel
theorem covered70 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 70 = true := by decide +kernel
theorem covered71 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 71 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (64+j) = true := by
  interval_cases j
  · exact covered64
  · exact covered65
  · exact covered66
  · exact covered67
  · exact covered68
  · exact covered69
  · exact covered70
  · exact covered71

#print axioms covered64
#print axioms covered65
#print axioms covered66
#print axioms covered67
#print axioms covered68
#print axioms covered69
#print axioms covered70
#print axioms covered71

end ABG4.R42SlopeVerifiedRows.Block064
