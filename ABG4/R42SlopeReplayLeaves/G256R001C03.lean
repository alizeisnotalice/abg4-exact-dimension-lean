module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨1,48,65303654855996,60611823442788,69995486269204,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 1 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨1,49,71105555675205,66367999383833,75843111966577,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 1 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def data50 : Proposal := ⟨1,50,76970172392586,72194020602243,81746324182929,0,0⟩
theorem checked50 : AcceptsUsing corners sharedCharacters (factor 0) data50 := by decide +kernel
def certificate50 : CheckedProposal 0 1 50 := ⟨data50,rfl,rfl,sharedCharacters,corners,checked50⟩

def data51 : Proposal := ⟨1,51,82888812830382,78078893480679,87698732180084,0,0⟩
theorem checked51 : AcceptsUsing corners sharedCharacters (factor 0) data51 := by decide +kernel
def certificate51 : CheckedProposal 0 1 51 := ⟨data51,rfl,rfl,sharedCharacters,corners,checked51⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 50
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate50
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 51
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate51
        ·
          exact none

#print axioms checked48
#print axioms checked49
#print axioms checked50
#print axioms checked51

end ABG4.R42SlopeReplayLeaves.G256R001C03
