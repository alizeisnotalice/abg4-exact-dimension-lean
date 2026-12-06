module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R005C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data200 : Proposal := ⟨5,200,86526916349835,81890136054772,91163696644897,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 5 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨5,201,80607816678963,76011146961614,85204486396311,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 5 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨5,202,74741091236870,70188757521298,79293424952442,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 5 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨5,203,68933512494079,64431311642115,73435713346044,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 5 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨5,204,63194558092217,58750624667178,67638491517256,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 5 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨5,205,57537474062828,53163136653648,61911811472008,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 5 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨5,206,51980423207960,47691106650912,56269739765009,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 5 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨5,207,46547628643557,42363710761892,50731546525222,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 5 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 5 ∧ j = 200
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate200
  ·
    by_cases h : k = 0 ∧ i = 5 ∧ j = 201
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate201
    ·
      by_cases h : k = 0 ∧ i = 5 ∧ j = 202
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate202
      ·
        by_cases h : k = 0 ∧ i = 5 ∧ j = 203
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate203
        ·
          by_cases h : k = 0 ∧ i = 5 ∧ j = 204
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate204
          ·
            by_cases h : k = 0 ∧ i = 5 ∧ j = 205
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate205
            ·
              by_cases h : k = 0 ∧ i = 5 ∧ j = 206
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate206
              ·
                by_cases h : k = 0 ∧ i = 5 ∧ j = 207
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate207
                ·
                  exact none

#print axioms checked200
#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R005C12
