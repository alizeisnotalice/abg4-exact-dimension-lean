module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R189C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨189,736,142032977640362,141248690476007,142817264804718,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 189 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨189,737,140950236500863,140165714768779,141734758232948,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 189 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 189 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 189 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      exact none

#print axioms checked736
#print axioms checked737

end ABG4.R42SlopeReplayLeaves.G1024R189C46
