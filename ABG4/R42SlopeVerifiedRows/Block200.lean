module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block200

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered200 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 200 = true := by decide +kernel
theorem covered201 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 201 = true := by decide +kernel
theorem covered202 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 202 = true := by decide +kernel
theorem covered203 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 203 = true := by decide +kernel
theorem covered204 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 204 = true := by decide +kernel
theorem covered205 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 205 = true := by decide +kernel
theorem covered206 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 206 = true := by decide +kernel
theorem covered207 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 207 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (200+j) = true := by
  interval_cases j
  · exact covered200
  · exact covered201
  · exact covered202
  · exact covered203
  · exact covered204
  · exact covered205
  · exact covered206
  · exact covered207

#print axioms covered200
#print axioms covered201
#print axioms covered202
#print axioms covered203
#print axioms covered204
#print axioms covered205
#print axioms covered206
#print axioms covered207

end ABG4.R42SlopeVerifiedRows.Block200
