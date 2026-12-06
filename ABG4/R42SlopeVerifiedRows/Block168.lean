module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block168

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered168 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 168 = true := by decide +kernel
theorem covered169 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 169 = true := by decide +kernel
theorem covered170 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 170 = true := by decide +kernel
theorem covered171 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 171 = true := by decide +kernel
theorem covered172 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 172 = true := by decide +kernel
theorem covered173 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 173 = true := by decide +kernel
theorem covered174 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 174 = true := by decide +kernel
theorem covered175 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 175 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (168+j) = true := by
  interval_cases j
  · exact covered168
  · exact covered169
  · exact covered170
  · exact covered171
  · exact covered172
  · exact covered173
  · exact covered174
  · exact covered175

#print axioms covered168
#print axioms covered169
#print axioms covered170
#print axioms covered171
#print axioms covered172
#print axioms covered173
#print axioms covered174
#print axioms covered175

end ABG4.R42SlopeVerifiedRows.Block168
