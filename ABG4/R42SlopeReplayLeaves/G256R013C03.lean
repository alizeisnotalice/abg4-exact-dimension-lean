module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data62 : Proposal := ⟨13,62,189845824663346,184903285739808,194788363586883,0,0⟩
theorem checked62 : AcceptsUsing corners sharedCharacters (factor 0) data62 := by decide +kernel
def certificate62 : CheckedProposal 0 13 62 := ⟨data62,rfl,rfl,sharedCharacters,corners,checked62⟩

def data63 : Proposal := ⟨13,63,195652337080360,190777623251897,200527050908824,0,0⟩
theorem checked63 : AcceptsUsing corners sharedCharacters (factor 0) data63 := by decide +kernel
def certificate63 : CheckedProposal 0 13 63 := ⟨data63,rfl,rfl,sharedCharacters,corners,checked63⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 62
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate62
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 63
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate63
    ·
      exact none

#print axioms checked62
#print axioms checked63

end ABG4.R42SlopeReplayLeaves.G256R013C03
