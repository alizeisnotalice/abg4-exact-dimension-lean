module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R197C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data718 : Proposal := ⟨197,718,164928126648899,164148696376008,165707556921790,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 197 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨197,719,163819291653267,163038722641566,164599860664968,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 197 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 197 ∧ j = 718
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate718
  ·
    by_cases h : k = 2 ∧ i = 197 ∧ j = 719
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate719
    ·
      exact none

#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R197C44
