module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data201 : Proposal := ⟨4,201,83319732991222,78670007860834,87969458121610,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 4 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨4,202,77417205694789,72808050916167,82026360473411,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 4 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨4,203,71569639830202,67006053096026,76133226564378,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 4 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨4,204,65785278021491,61274289378745,70296266664236,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 4 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨4,205,60075682288858,55627193272131,64524171305585,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 4 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨4,206,54456865534055,50084563106034,58829167962076,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 4 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨4,207,48950468995018,44672745977615,53228192012420,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 4 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 201
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate201
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 202
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate202
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 203
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate203
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 204
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate204
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 205
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate205
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 206
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate206
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 207
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate207
              ·
                exact none

#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R004C12
