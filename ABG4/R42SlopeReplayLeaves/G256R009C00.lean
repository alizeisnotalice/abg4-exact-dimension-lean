module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data9 : Proposal := ⟨9,9,5208361345688,5151523570725,5265199120651,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 9 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨9,10,5195276933467,5110723316536,5279830550399,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 9 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨9,11,5153272471944,5038976875213,5267568068675,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 9 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨9,12,5081209435672,4937649012927,5224769858418,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 9 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨9,13,4978938294591,4807574724902,5150301864281,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 9 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨9,14,4847444967338,4650852553777,5044037380900,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 9 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨9,15,4689020608469,4471039330865,4907001886073,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 9 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 9
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate9
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 10
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate10
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 11
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate11
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 12
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate12
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 13
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate13
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 14
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate14
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 15
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate15
              ·
                exact none

#print axioms checked9
#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R009C00
