module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R186C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨186,736,140854028317392,140073497027119,141634559607664,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 186 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨186,737,139757115194270,138976377929804,140537852458737,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 186 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 186 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 186 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      exact none

#print axioms checked736
#print axioms checked737

end ABG4.R42SlopeReplayLeaves.G1024R186C46
