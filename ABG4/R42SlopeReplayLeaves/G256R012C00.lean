module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data12 : Proposal := ⟨12,12,4727866305858,4512722936290,4943009675425,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 12 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨12,13,4562791992131,4330558939259,4795025045003,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 12 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨12,14,4379415753146,4135778047796,4623053458495,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 12 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨12,15,4183367040351,3931117118191,4435616962512,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 12 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 12
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate12
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 13
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate13
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 14
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate14
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 15
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate15
        ·
          exact none

#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R012C00
