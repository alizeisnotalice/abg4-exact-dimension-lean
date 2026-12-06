module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block136

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered136 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 136 = true := by decide +kernel
theorem covered137 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 137 = true := by decide +kernel
theorem covered138 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 138 = true := by decide +kernel
theorem covered139 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 139 = true := by decide +kernel
theorem covered140 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 140 = true := by decide +kernel
theorem covered141 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 141 = true := by decide +kernel
theorem covered142 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 142 = true := by decide +kernel
theorem covered143 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 143 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (136+j) = true := by
  interval_cases j
  · exact covered136
  · exact covered137
  · exact covered138
  · exact covered139
  · exact covered140
  · exact covered141
  · exact covered142
  · exact covered143

#print axioms covered136
#print axioms covered137
#print axioms covered138
#print axioms covered139
#print axioms covered140
#print axioms covered141
#print axioms covered142
#print axioms covered143

end ABG4.R42SlopeVerifiedRows.Block136
