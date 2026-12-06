module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block040

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered40 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 40 = true := by decide +kernel
theorem covered41 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 41 = true := by decide +kernel
theorem covered42 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 42 = true := by decide +kernel
theorem covered43 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 43 = true := by decide +kernel
theorem covered44 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 44 = true := by decide +kernel
theorem covered45 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 45 = true := by decide +kernel
theorem covered46 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 46 = true := by decide +kernel
theorem covered47 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 47 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (40+j) = true := by
  interval_cases j
  · exact covered40
  · exact covered41
  · exact covered42
  · exact covered43
  · exact covered44
  · exact covered45
  · exact covered46
  · exact covered47

#print axioms covered40
#print axioms covered41
#print axioms covered42
#print axioms covered43
#print axioms covered44
#print axioms covered45
#print axioms covered46
#print axioms covered47

end ABG4.R42SlopeVerifiedRows.Block040
