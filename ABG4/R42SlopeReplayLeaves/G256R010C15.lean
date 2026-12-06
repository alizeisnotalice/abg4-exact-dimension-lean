module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨10,240,5076784456411,4986166394703,5167402518119,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 10 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨10,241,5002889832853,4901727567577,5104052098130,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 10 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨10,242,4920296463815,4809665861972,5030927065658,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 10 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨10,243,4833366217620,4714575349567,4952157085673,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 10 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨10,244,4746443492212,4620734319066,4872152665358,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 10 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨10,245,4663714058340,4533024443573,4794403673106,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 10 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              exact none

#print axioms checked240
#print axioms checked241
#print axioms checked242
#print axioms checked243
#print axioms checked244
#print axioms checked245

end ABG4.R42SlopeReplayLeaves.G256R010C15
