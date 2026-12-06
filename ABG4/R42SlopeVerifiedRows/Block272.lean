module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block272

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered272 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 272 = true := by decide +kernel
theorem covered273 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 273 = true := by decide +kernel
theorem covered274 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 274 = true := by decide +kernel
theorem covered275 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 275 = true := by decide +kernel
theorem covered276 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 276 = true := by decide +kernel
theorem covered277 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 277 = true := by decide +kernel
theorem covered278 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 278 = true := by decide +kernel
theorem covered279 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 279 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (272+j) = true := by
  interval_cases j
  · exact covered272
  · exact covered273
  · exact covered274
  · exact covered275
  · exact covered276
  · exact covered277
  · exact covered278
  · exact covered279

#print axioms covered272
#print axioms covered273
#print axioms covered274
#print axioms covered275
#print axioms covered276
#print axioms covered277
#print axioms covered278
#print axioms covered279

end ABG4.R42SlopeVerifiedRows.Block272
