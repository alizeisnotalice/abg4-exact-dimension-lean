module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨2,48,68300789682352,63561241056976,73040338307729,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 2 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨2,49,74131459876408,69351041533743,78911878219073,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 2 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def data50 : Proposal := ⟨2,50,80020293490089,75204734656281,84835852323897,0,0⟩
theorem checked50 : AcceptsUsing corners sharedCharacters (factor 0) data50 := by decide +kernel
def certificate50 : CheckedProposal 0 2 50 := ⟨data50,rfl,rfl,sharedCharacters,corners,checked50⟩

def data51 : Proposal := ⟨2,51,85960028111593,81113184350622,90806871872563,0,0⟩
theorem checked51 : AcceptsUsing corners sharedCharacters (factor 0) data51 := by decide +kernel
def certificate51 : CheckedProposal 0 2 51 := ⟨data51,rfl,rfl,sharedCharacters,corners,checked51⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 50
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate50
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 51
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate51
        ·
          exact none

#print axioms checked48
#print axioms checked49
#print axioms checked50
#print axioms checked51

end ABG4.R42SlopeReplayLeaves.G256R002C03
