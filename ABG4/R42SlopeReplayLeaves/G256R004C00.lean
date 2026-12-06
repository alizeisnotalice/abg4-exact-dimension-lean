module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data4 : Proposal := ⟨4,4,4206320186557,4004971356686,4407669016428,0,0⟩
theorem checked4 : AcceptsUsing corners sharedCharacters (factor 0) data4 := by decide +kernel
def certificate4 : CheckedProposal 0 4 4 := ⟨data4,rfl,rfl,sharedCharacters,corners,checked4⟩

def data5 : Proposal := ⟨4,5,4358515517133,4157479259172,4559551775094,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 4 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨4,6,4512961399881,4316344936290,4709577863472,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 4 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨4,7,4663953934625,4474823416099,4853084453150,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 4 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨4,8,4805862400434,4628589289286,4983135511582,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 4 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨4,9,4933285777267,4772152133919,5094419420614,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 4 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨4,10,5041193995882,4900113994810,5182273996955,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 4 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨4,11,5125054841833,5007482090762,5242627592903,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 4 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨4,12,5180949195234,5089791785558,5272106604911,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 4 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨4,13,5205678650331,5143218104667,5268139195996,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 4 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨4,14,5196870591381,5118553380137,5275187802626,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 4 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨4,15,5153086602434,5043488363344,5262684841525,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 4 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 4
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate4
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 5
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate5
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 6
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate6
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 7
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate7
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 8
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate8
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 9
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate9
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 10
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate10
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 11
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate11
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 12
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate12
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 13
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate13
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 14
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate14
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 15
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate15
                        ·
                          exact none

#print axioms checked4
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

end ABG4.R42SlopeReplayLeaves.G256R004C00
