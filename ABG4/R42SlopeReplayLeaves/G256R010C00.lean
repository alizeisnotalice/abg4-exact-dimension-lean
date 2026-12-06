module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data10 : Proposal := ⟨10,10,5155131268601,5041641667205,5268620869997,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 10 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨10,11,5086481999798,4944326879904,5228637119692,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 10 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨10,12,4988896620343,4819290721733,5158502518954,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 10 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨10,13,4863008468207,4668234341335,5057782595078,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 10 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨10,14,4710679749246,4494233832056,4927125666436,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 10 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨10,15,4535192396867,4301959962976,4768424830758,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 10 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 10
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate10
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 11
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate11
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 12
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate12
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 13
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate13
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 14
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate14
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 15
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate15
            ·
              exact none

#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R010C00
