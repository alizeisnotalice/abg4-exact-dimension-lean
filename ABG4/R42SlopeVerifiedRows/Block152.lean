module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block152

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered152 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 152 = true := by decide +kernel
theorem covered153 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 153 = true := by decide +kernel
theorem covered154 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 154 = true := by decide +kernel
theorem covered155 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 155 = true := by decide +kernel
theorem covered156 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 156 = true := by decide +kernel
theorem covered157 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 157 = true := by decide +kernel
theorem covered158 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 158 = true := by decide +kernel
theorem covered159 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 159 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (152+j) = true := by
  interval_cases j
  · exact covered152
  · exact covered153
  · exact covered154
  · exact covered155
  · exact covered156
  · exact covered157
  · exact covered158
  · exact covered159

#print axioms covered152
#print axioms covered153
#print axioms covered154
#print axioms covered155
#print axioms covered156
#print axioms covered157
#print axioms covered158
#print axioms covered159

end ABG4.R42SlopeVerifiedRows.Block152
