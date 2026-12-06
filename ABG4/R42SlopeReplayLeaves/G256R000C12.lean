module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data203 : Proposal := ⟨0,203,82841223789693,78078590007169,87603857572217,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 0 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨0,204,76920785574073,72193747163014,81647823985132,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 0 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨0,205,71054267164273,66367832862458,75740701466088,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 0 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨0,206,65250411639536,60611858150210,69888965128862,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 0 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨0,207,59521479744594,54941263059888,64101696429299,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 0 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 203
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate203
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 204
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate204
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 205
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate205
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 206
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate206
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 207
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate207
          ·
            exact none

#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R000C12
