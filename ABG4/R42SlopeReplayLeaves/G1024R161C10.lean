module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R161C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data161 : Proposal := ⟨161,161,179571600636782,178178207923671,180964993349893,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 2) data161 := by decide +kernel
def certificate161 : CheckedProposal 2 161 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨161,162,180894508378964,179503340462896,182285676295031,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 2) data162 := by decide +kernel
def certificate162 : CheckedProposal 2 161 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨161,163,182217277507009,180828475171794,183606079842224,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 161 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨161,164,183539745744380,182153447717118,184926043771642,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 2) data164 := by decide +kernel
def certificate164 : CheckedProposal 2 161 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨161,165,184861752377083,183478095201278,186245409552888,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 2) data165 := by decide +kernel
def certificate165 : CheckedProposal 2 161 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 161 ∧ j = 161
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate161
  ·
    by_cases h : k = 2 ∧ i = 161 ∧ j = 162
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate162
    ·
      by_cases h : k = 2 ∧ i = 161 ∧ j = 163
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate163
      ·
        by_cases h : k = 2 ∧ i = 161 ∧ j = 164
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate164
        ·
          by_cases h : k = 2 ∧ i = 161 ∧ j = 165
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate165
          ·
            exact none

#print axioms checked161
#print axioms checked162
#print axioms checked163
#print axioms checked164
#print axioms checked165

end ABG4.R42SlopeReplayLeaves.G1024R161C10
