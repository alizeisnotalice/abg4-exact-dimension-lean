module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨13,240,5145699563155,5067009625620,5224389500691,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 13 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨13,241,5103881500398,5016013568614,5191749432181,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 13 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨13,242,5057092640219,4961478595348,5152706685090,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 13 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        exact none

#print axioms checked240
#print axioms checked241
#print axioms checked242

end ABG4.R42SlopeReplayLeaves.G256R013C15
