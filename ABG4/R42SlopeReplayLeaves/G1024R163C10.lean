module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R163C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data163 : Proposal := ⟨163,163,184845743608724,183461958348611,186229528868836,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 163 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 163 ∧ j = 163
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate163
  ·
    exact none

#print axioms checked163

end ABG4.R42SlopeReplayLeaves.G1024R163C10
