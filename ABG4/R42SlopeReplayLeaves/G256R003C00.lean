module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R003C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data3 : Proposal := ⟨3,3,3917853087053,3726681937827,4109024236279,0,0⟩
theorem checked3 : AcceptsUsing corners sharedCharacters (factor 0) data3 := by decide +kernel
def certificate3 : CheckedProposal 0 3 3 := ⟨data3,rfl,rfl,sharedCharacters,corners,checked3⟩

def data4 : Proposal := ⟨3,4,4061981916931,3864640360704,4259323473158,0,0⟩
theorem checked4 : AcceptsUsing corners sharedCharacters (factor 0) data4 := by decide +kernel
def certificate4 : CheckedProposal 0 3 4 := ⟨data4,rfl,rfl,sharedCharacters,corners,checked4⟩

def data5 : Proposal := ⟨3,5,4217323929614,4017151784886,4417496074341,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 3 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨3,6,4378252503081,4179657134536,4576847871626,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 3 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨3,7,4538953046304,4345620890627,4732285201981,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 3 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨3,8,4693603260783,4509238988278,4877967533289,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 3 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨3,9,4836539830205,4665235622599,5007844037810,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 3 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨3,10,4962409099436,4808356719844,5116461479028,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 3 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨3,11,5066301707509,4933285465296,5199317949722,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 3 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨3,12,5143873149936,5035181047624,5252565252248,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 3 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨3,13,5191453822297,5109795200081,5273112444512,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 3 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨3,14,5206153281790,5149686542292,5262620021289,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 3 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨3,15,5185964349261,5098290414778,5273638283744,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 3 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 3 ∧ j = 3
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate3
  ·
    by_cases h : k = 0 ∧ i = 3 ∧ j = 4
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate4
    ·
      by_cases h : k = 0 ∧ i = 3 ∧ j = 5
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate5
      ·
        by_cases h : k = 0 ∧ i = 3 ∧ j = 6
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate6
        ·
          by_cases h : k = 0 ∧ i = 3 ∧ j = 7
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate7
          ·
            by_cases h : k = 0 ∧ i = 3 ∧ j = 8
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate8
            ·
              by_cases h : k = 0 ∧ i = 3 ∧ j = 9
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate9
              ·
                by_cases h : k = 0 ∧ i = 3 ∧ j = 10
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate10
                ·
                  by_cases h : k = 0 ∧ i = 3 ∧ j = 11
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate11
                  ·
                    by_cases h : k = 0 ∧ i = 3 ∧ j = 12
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate12
                    ·
                      by_cases h : k = 0 ∧ i = 3 ∧ j = 13
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate13
                      ·
                        by_cases h : k = 0 ∧ i = 3 ∧ j = 14
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate14
                        ·
                          by_cases h : k = 0 ∧ i = 3 ∧ j = 15
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate15
                          ·
                            exact none

#print axioms checked3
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

end ABG4.R42SlopeReplayLeaves.G256R003C00
