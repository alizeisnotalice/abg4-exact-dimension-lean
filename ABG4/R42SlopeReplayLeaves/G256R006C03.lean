module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨6,48,80904662608684,76012312083937,85797013133432,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 6 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨6,49,86813525329027,81891263965605,91735786692450,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 6 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      exact none

#print axioms checked48
#print axioms checked49

end ABG4.R42SlopeReplayLeaves.G256R006C03
