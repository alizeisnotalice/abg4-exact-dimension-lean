module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R162C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data162 : Proposal := ⟨162,162,182213214707574,180824380728280,183602048686867,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 2) data162 := by decide +kernel
def certificate162 : CheckedProposal 2 162 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨162,163,183531680576906,182145318868188,184918042285624,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 162 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 162 ∧ j = 162
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate162
  ·
    by_cases h : k = 2 ∧ i = 162 ∧ j = 163
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate163
    ·
      exact none

#print axioms checked162
#print axioms checked163

end ABG4.R42SlopeReplayLeaves.G1024R162C10
