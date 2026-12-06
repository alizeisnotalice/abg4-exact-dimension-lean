module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R014C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data14 : Proposal := ⟨14,14,4000336106989,3742729600107,4257942613871,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 14 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨14,15,3810561169277,3556606629417,4064515709136,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 14 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 14 ∧ j = 14
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate14
  ·
    by_cases h : k = 0 ∧ i = 14 ∧ j = 15
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate15
    ·
      exact none

#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R014C00
