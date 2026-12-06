module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R158C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data158 : Proposal := ⟨158,158,171601840067380,170197886866354,173005793268406,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 2) data158 := by decide +kernel
def certificate158 : CheckedProposal 2 158 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨158,159,172935153768824,171532632067459,174337675470188,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 2) data159 := by decide +kernel
def certificate159 : CheckedProposal 2 158 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 158 ∧ j = 158
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate158
  ·
    by_cases h : k = 2 ∧ i = 158 ∧ j = 159
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate159
    ·
      exact none

#print axioms checked158
#print axioms checked159

end ABG4.R42SlopeReplayLeaves.G1024R158C09
