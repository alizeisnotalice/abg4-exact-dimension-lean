module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data202 : Proposal := ⟨2,202,82984165737905,78274694358204,87693637117605,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 2 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨2,203,77069116427627,72397515936967,81740716918286,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 2 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨2,204,71208298840828,66579633170577,75836964511078,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 2 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨2,205,65410303925121,60831813956838,69988793893403,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 2 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨2,206,59687180112997,55169164420208,64205195805787,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 2 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨2,207,54055590730774,49612365779748,58498815681799,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 2 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 202
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate202
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 203
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate203
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 204
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate204
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 205
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate205
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 206
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate206
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 207
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate207
            ·
              exact none

#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R002C12
