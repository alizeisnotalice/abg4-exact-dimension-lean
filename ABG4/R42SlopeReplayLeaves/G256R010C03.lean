module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨10,48,94382175637818,89365805499571,99398545776064,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 10 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data63 : Proposal := ⟨10,63,185505175246740,180588845620138,190421504873343,0,0⟩
theorem checked63 : AcceptsUsing corners sharedCharacters (factor 0) data63 := by decide +kernel
def certificate63 : CheckedProposal 0 10 63 := ⟨data63,rfl,rfl,sharedCharacters,corners,checked63⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 63
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate63
    ·
      exact none

#print axioms checked48
#print axioms checked63

end ABG4.R42SlopeReplayLeaves.G256R010C03
