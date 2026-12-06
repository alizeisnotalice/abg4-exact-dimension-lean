module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data8 : Proposal := ⟨8,8,5154548222408,5045612777128,5263483667688,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 8 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨8,9,5194522982580,5110990799813,5278055165346,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 8 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨8,10,5208274774799,5152090227270,5264459322328,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 8 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨8,11,5193213846827,5106875386283,5279552307371,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 8 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨8,12,5147552737821,5030863928435,5264241547206,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 8 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨8,13,5070426957805,4924104811883,5216749103728,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 8 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨8,14,4962027797986,4787815739749,5136239856222,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 8 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨8,15,4823754123848,4624556047732,5022952199965,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 8 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 8
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate8
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 9
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate9
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 10
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate10
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 11
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate11
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 12
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate12
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 13
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate13
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 14
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate14
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 15
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate15
                ·
                  exact none

#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R008C00
