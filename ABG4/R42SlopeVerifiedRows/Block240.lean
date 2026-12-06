module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block240

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered240 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 240 = true := by decide +kernel
theorem covered241 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 241 = true := by decide +kernel
theorem covered242 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 242 = true := by decide +kernel
theorem covered243 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 243 = true := by decide +kernel
theorem covered244 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 244 = true := by decide +kernel
theorem covered245 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 245 = true := by decide +kernel
theorem covered246 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 246 = true := by decide +kernel
theorem covered247 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 247 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (240+j) = true := by
  interval_cases j
  · exact covered240
  · exact covered241
  · exact covered242
  · exact covered243
  · exact covered244
  · exact covered245
  · exact covered246
  · exact covered247

#print axioms covered240
#print axioms covered241
#print axioms covered242
#print axioms covered243
#print axioms covered244
#print axioms covered245
#print axioms covered246
#print axioms covered247

end ABG4.R42SlopeVerifiedRows.Block240
