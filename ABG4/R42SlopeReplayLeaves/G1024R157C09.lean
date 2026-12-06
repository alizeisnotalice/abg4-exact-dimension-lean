module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R157C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data157 : Proposal := ⟨157,157,168933631198456,167527246375641,170340016021271,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 2) data157 := by decide +kernel
def certificate157 : CheckedProposal 2 157 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨157,158,170269391671901,168864160047847,171674623295954,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 2) data158 := by decide +kernel
def certificate158 : CheckedProposal 2 157 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨157,159,171606134887253,170202211130404,173010058644101,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 2) data159 := by decide +kernel
def certificate159 : CheckedProposal 2 157 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 157 ∧ j = 157
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate157
  ·
    by_cases h : k = 2 ∧ i = 157 ∧ j = 158
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate158
    ·
      by_cases h : k = 2 ∧ i = 157 ∧ j = 159
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate159
      ·
        exact none

#print axioms checked157
#print axioms checked158
#print axioms checked159

end ABG4.R42SlopeReplayLeaves.G1024R157C09
