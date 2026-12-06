module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block048

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered48 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 48 = true := by decide +kernel
theorem covered49 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 49 = true := by decide +kernel
theorem covered50 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 50 = true := by decide +kernel
theorem covered51 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 51 = true := by decide +kernel
theorem covered52 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 52 = true := by decide +kernel
theorem covered53 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 53 = true := by decide +kernel
theorem covered54 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 54 = true := by decide +kernel
theorem covered55 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 55 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (48+j) = true := by
  interval_cases j
  · exact covered48
  · exact covered49
  · exact covered50
  · exact covered51
  · exact covered52
  · exact covered53
  · exact covered54
  · exact covered55

#print axioms covered48
#print axioms covered49
#print axioms covered50
#print axioms covered51
#print axioms covered52
#print axioms covered53
#print axioms covered54
#print axioms covered55

end ABG4.R42SlopeVerifiedRows.Block048
