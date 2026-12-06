module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨8,48,87539221284192,82583704480341,92494738088043,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 8 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨8,49,93473179297519,88489384294585,98456974300453,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 8 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      exact none

#print axioms checked48
#print axioms checked49

end ABG4.R42SlopeReplayLeaves.G256R008C03
