module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data202 : Proposal := ⟨1,202,85866370317834,81112613431550,90620127204117,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 1 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨1,203,79923175981786,75204158110548,84642193853024,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 1 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨1,204,74030636801011,69350596612503,78710676989519,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 1 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨1,205,68196099108528,63561097766227,72831100450828,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 1 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨1,206,62429864259131,57848628170659,67011100347604,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 1 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨1,207,56746302620638,52231167967215,61261437274060,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 1 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 202
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate202
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 203
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate203
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 204
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate204
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 205
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate205
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 206
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate206
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 207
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

end ABG4.R42SlopeReplayLeaves.G256R001C12
