module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data6 : Proposal := ⟨6,6,4780275084004,4598139006001,4962411162007,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 6 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨6,7,4902251914000,4733864080702,5070639747298,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 6 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨6,8,5009613209717,4859035715566,5160190703868,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 6 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨6,9,5097642731965,4968557838784,5226727625145,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 6 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨6,10,5162102032358,5057720476127,5266483588589,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 6 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨6,11,5199346784147,5122322275309,5276371292986,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 6 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨6,12,5206437240714,5142607472721,5270267008707,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 6 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨6,13,5181247570774,5086235043195,5276260098354,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 6 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨6,14,5122579671125,4996685766854,5248473575396,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 6 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨6,15,5030287797392,4874807444207,5185768150578,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 6 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 6
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate6
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 7
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate7
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 8
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate8
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 9
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate9
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 10
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate10
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 11
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate11
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 12
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate12
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 13
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate13
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 14
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate14
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 15
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate15
                    ·
                      exact none

#print axioms checked6
#print axioms checked7
#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R006C00
