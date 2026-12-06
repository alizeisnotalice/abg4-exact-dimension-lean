module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data199 : Proposal := ⟨6,199,89786312630223,85163555055851,94409070204596,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 6 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨6,200,83852788244599,79270026273475,88435550215724,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 6 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨6,201,77969788252084,73430692439049,82508884065120,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 6 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨6,202,72142900908586,67652291006197,76633510810975,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 6 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨6,203,66379840065315,61944376076990,70815304053640,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 6 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨6,204,60691428451507,56320398960938,65062457942076,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 6 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨6,205,55092689676829,50798870190616,59386509163042,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 6 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨6,206,49603990519702,45404510989416,53803470049988,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 6 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨6,207,44252115188539,40169220144230,48335010232848,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 6 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 199
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate199
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 200
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate200
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 201
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate201
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 202
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate202
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 203
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate203
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 204
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate204
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 205
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate205
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 206
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate206
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 207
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

end ABG4.R42SlopeReplayLeaves.G256R006C12
