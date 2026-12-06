module
public import ABG4.R42SlopeVerifiedDirectory

@[expose] public section
namespace ABG4.R42SlopeVerifiedRows.Block144

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

theorem covered144 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 144 = true := by decide +kernel
theorem covered145 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 145 = true := by decide +kernel
theorem covered146 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 146 = true := by decide +kernel
theorem covered147 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 147 = true := by decide +kernel
theorem covered148 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 148 = true := by decide +kernel
theorem covered149 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 149 = true := by decide +kernel
theorem covered150 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 150 = true := by decide +kernel
theorem covered151 : coveredRow ABG4.R42SlopeVerifiedDirectory.ledger 151 = true := by decide +kernel

theorem checked (j : ℕ) (hj : j < 8) :
    coveredRow ABG4.R42SlopeVerifiedDirectory.ledger (144+j) = true := by
  interval_cases j
  · exact covered144
  · exact covered145
  · exact covered146
  · exact covered147
  · exact covered148
  · exact covered149
  · exact covered150
  · exact covered151

#print axioms covered144
#print axioms covered145
#print axioms covered146
#print axioms covered147
#print axioms covered148
#print axioms covered149
#print axioms covered150
#print axioms covered151

end ABG4.R42SlopeVerifiedRows.Block144
