module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R211C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data734 : Proposal := ⟨211,734,154418177917858,153618422808340,155217933027376,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 211 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨211,735,153426292544441,152625980157577,154226604931305,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 211 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 211 ∧ j = 734
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate734
  ·
    by_cases h : k = 2 ∧ i = 211 ∧ j = 735
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate735
    ·
      exact none

#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R211C45
