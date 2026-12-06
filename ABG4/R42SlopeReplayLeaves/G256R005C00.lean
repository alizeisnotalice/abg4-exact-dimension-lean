module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R005C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data5 : Proposal := ⟨5,5,4504161360472,4306537770439,4701784950505,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 5 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨5,6,4648750850014,4457207728147,4840293971881,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 5 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨5,7,4786759950234,4605847020394,4967672880075,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 5 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨5,8,4912811610936,4746861319500,5078761902373,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 5 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨5,9,5021822485103,4874842312160,5168802658045,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 5 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨5,10,5109135779928,4984711489989,5233560069867,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 5 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨5,11,5170641960665,5071849444221,5269434477108,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 5 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨5,12,5202890552960,5132212887280,5273568218639,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 5 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨5,13,5203197475998,5132899370528,5273495581468,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 5 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨5,14,5169753261159,5068097201600,5271409320719,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 5 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨5,15,5101738265388,4969320887441,5234155643335,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 5 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 5 ∧ j = 5
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate5
  ·
    by_cases h : k = 0 ∧ i = 5 ∧ j = 6
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate6
    ·
      by_cases h : k = 0 ∧ i = 5 ∧ j = 7
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate7
      ·
        by_cases h : k = 0 ∧ i = 5 ∧ j = 8
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate8
        ·
          by_cases h : k = 0 ∧ i = 5 ∧ j = 9
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate9
          ·
            by_cases h : k = 0 ∧ i = 5 ∧ j = 10
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate10
            ·
              by_cases h : k = 0 ∧ i = 5 ∧ j = 11
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate11
              ·
                by_cases h : k = 0 ∧ i = 5 ∧ j = 12
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate12
                ·
                  by_cases h : k = 0 ∧ i = 5 ∧ j = 13
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate13
                  ·
                    by_cases h : k = 0 ∧ i = 5 ∧ j = 14
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate14
                    ·
                      by_cases h : k = 0 ∧ i = 5 ∧ j = 15
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate15
                      ·
                        exact none

#print axioms checked5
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

end ABG4.R42SlopeReplayLeaves.G256R005C00
