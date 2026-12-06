module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R011C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data11 : Proposal := ⟨11,11,4992184110797,4823172230582,5161195991012,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 11 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨11,12,4870718725520,4676878189298,5064559261741,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 11 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨11,13,4723581778916,4508106573266,4939056984565,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 11 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨11,14,4553607838313,4321024755170,4786190921456,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 11 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨11,15,4365185131181,4121553399129,4608816863233,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 11 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 11 ∧ j = 11
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate11
  ·
    by_cases h : k = 0 ∧ i = 11 ∧ j = 12
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate12
    ·
      by_cases h : k = 0 ∧ i = 11 ∧ j = 13
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate13
      ·
        by_cases h : k = 0 ∧ i = 11 ∧ j = 14
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate14
        ·
          by_cases h : k = 0 ∧ i = 11 ∧ j = 15
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate15
          ·
            exact none

#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R011C00
