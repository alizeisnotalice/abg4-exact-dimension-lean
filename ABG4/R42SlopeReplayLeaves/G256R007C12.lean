module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data199 : Proposal := ⟨7,199,87150556639538,82582885769669,91718227509407,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 7 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨7,200,81253567950604,76729338841246,85777797059962,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 7 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨7,201,75410544191729,70933842175929,79887246207530,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 7 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨7,202,69627752991205,65204046223057,74051459759353,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 7 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨7,203,63913945266083,59550800206664,68277090325501,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 7 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨7,204,58281373756820,53989253833565,62573493680074,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 7 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨7,205,52746896604890,48540005136003,56953788073777,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 7 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨7,206,47333087120653,43230175063551,51435999177756,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 7 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨7,207,42069200465880,38094196465165,46044204466596,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 7 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 199
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate199
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 200
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate200
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 201
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate201
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 202
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate202
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 203
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate203
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 204
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate204
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 205
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate205
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 206
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate206
                ·
                  by_cases h : k = 0 ∧ i = 7 ∧ j = 207
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate207
                  ·
                    exact none

#print axioms checked199
#print axioms checked200
#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R007C12
