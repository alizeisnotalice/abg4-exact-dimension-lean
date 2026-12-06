module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R210C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data734 : Proposal := ⟨210,734,153894997892084,153095559898413,154694435885756,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 210 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨210,735,152898856986576,152098874138475,153698839834677,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 210 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 210 ∧ j = 734
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate734
  ·
    by_cases h : k = 2 ∧ i = 210 ∧ j = 735
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate735
    ·
      exact none

#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R210C45
