module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data0 : Proposal := ⟨0,0,3389944246707,3308640138746,3471248354667,0,0⟩
theorem checked0 : AcceptsUsing corners sharedCharacters (factor 0) data0 := by decide +kernel
def certificate0 : CheckedProposal 0 0 0 := ⟨data0,rfl,rfl,sharedCharacters,corners,checked0⟩

def data1 : Proposal := ⟨0,1,3430620234401,3324858291049,3536382177753,0,0⟩
theorem checked1 : AcceptsUsing corners sharedCharacters (factor 0) data1 := by decide +kernel
def certificate1 : CheckedProposal 0 0 1 := ⟨data1,rfl,rfl,sharedCharacters,corners,checked1⟩

def data2 : Proposal := ⟨0,2,3502260040276,3374148085745,3630371994807,0,0⟩
theorem checked2 : AcceptsUsing corners sharedCharacters (factor 0) data2 := by decide +kernel
def certificate2 : CheckedProposal 0 0 2 := ⟨data2,rfl,rfl,sharedCharacters,corners,checked2⟩

def data3 : Proposal := ⟨0,3,3602232760553,3454689370384,3749776150722,0,0⟩
theorem checked3 : AcceptsUsing corners sharedCharacters (factor 0) data3 := by decide +kernel
def certificate3 : CheckedProposal 0 0 3 := ⟨data3,rfl,rfl,sharedCharacters,corners,checked3⟩

def data4 : Proposal := ⟨0,4,3726892976111,3563526008249,3890259943974,0,0⟩
theorem checked4 : AcceptsUsing corners sharedCharacters (factor 0) data4 := by decide +kernel
def certificate4 : CheckedProposal 0 0 4 := ⟨data4,rfl,rfl,sharedCharacters,corners,checked4⟩

def data5 : Proposal := ⟨0,5,3871734609121,3696696591938,4046772626304,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 0 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨0,6,4031571609870,3849401909769,4213741309971,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 0 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨0,7,4200733203087,4016196461286,4385269944889,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 0 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨0,8,4373262294871,4189849714755,4556674874987,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 0 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨0,9,4543107646059,4364462432136,4721752859981,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 0 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨0,10,4704303087014,4533996157483,4874610016544,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 0 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨0,11,4851129923036,4693412434651,5008847411421,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 0 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨0,12,4978261395188,4837185841763,5119336948613,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 0 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨0,13,5080890390138,4959790372726,5201990407549,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 0 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨0,14,5154843441081,5056918878310,5252768003851,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 0 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨0,15,5196685444372,5124548091502,5268822797241,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 0 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate0
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 1
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate1
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 2
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate2
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 3
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate3
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 4
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate4
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 5
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate5
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 6
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate6
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 7
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate7
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 8
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate8
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 9
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate9
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 10
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate10
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 11
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate11
                        ·
                          by_cases h : k = 0 ∧ i = 0 ∧ j = 12
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate12
                          ·
                            by_cases h : k = 0 ∧ i = 0 ∧ j = 13
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate13
                            ·
                              by_cases h : k = 0 ∧ i = 0 ∧ j = 14
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate14
                              ·
                                by_cases h : k = 0 ∧ i = 0 ∧ j = 15
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate15
                                ·
                                  exact none

#print axioms checked0
#print axioms checked1
#print axioms checked2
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

end ABG4.R42SlopeReplayLeaves.G256R000C00
