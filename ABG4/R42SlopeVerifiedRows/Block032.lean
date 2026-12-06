module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block032

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered32 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 32 = true := by decide +kernel
theorem covered33 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 33 = true := by decide +kernel
theorem covered34 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 34 = true := by decide +kernel
theorem covered35 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 35 = true := by decide +kernel
theorem covered36 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 36 = true := by decide +kernel
theorem covered37 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 37 = true := by decide +kernel
theorem covered38 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 38 = true := by decide +kernel
theorem covered39 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 39 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (32+j) = true := by
  interval_cases j
  · exact covered32
  · exact covered33
  · exact covered34
  · exact covered35
  · exact covered36
  · exact covered37
  · exact covered38
  · exact covered39

#print axioms covered32
#print axioms covered33
#print axioms covered34
#print axioms covered35
#print axioms covered36
#print axioms covered37
#print axioms covered38
#print axioms covered39

end ABG4.R42SlopeVerifiedRows.Block032
