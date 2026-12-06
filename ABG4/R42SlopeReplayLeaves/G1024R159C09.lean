module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R159C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data159 : Proposal := ⟨159,159,174264922062665,172863953770194,175665890355137,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 2) data159 := by decide +kernel
def certificate159 : CheckedProposal 2 159 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 159 ∧ j = 159
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate159
  ·
    exact none

#print axioms checked159

end ABG4.R42SlopeReplayLeaves.G1024R159C09
