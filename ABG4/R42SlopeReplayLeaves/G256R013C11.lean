module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨13,176,209796805203981,205648695642520,213944914765441,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 13 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨13,177,204206594772642,199985979504191,208427210041093,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 13 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨13,178,198525311930089,194236426721479,202814197138699,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 13 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨13,179,192758883043147,188406636476793,197111129609501,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 13 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨13,180,186914090841866,182504085556232,191324096127501,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 13 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            exact none

#print axioms checked176
#print axioms checked177
#print axioms checked178
#print axioms checked179
#print axioms checked180

end ABG4.R42SlopeReplayLeaves.G256R013C11
