module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data1 : Proposal := ⟨1,1,3486513772906,3357843262259,3615184283552,0,0⟩
theorem checked1 : AcceptsUsing corners sharedCharacters (factor 0) data1 := by decide +kernel
def certificate1 : CheckedProposal 0 1 1 := ⟨data1,rfl,rfl,sharedCharacters,corners,checked1⟩

def data2 : Proposal := ⟨1,2,3571907741635,3422980720089,3720834763182,0,0⟩
theorem checked2 : AcceptsUsing corners sharedCharacters (factor 0) data2 := by decide +kernel
def certificate2 : CheckedProposal 0 1 2 := ⟨data2,rfl,rfl,sharedCharacters,corners,checked2⟩

def data3 : Proposal := ⟨1,3,3683668291608,3517872350447,3849464232768,0,0⟩
theorem checked3 : AcceptsUsing corners sharedCharacters (factor 0) data3 := by decide +kernel
def certificate3 : CheckedProposal 0 1 3 := ⟨data3,rfl,rfl,sharedCharacters,corners,checked3⟩

def data4 : Proposal := ⟨1,4,3817725753671,3639048090897,3996403416444,0,0⟩
theorem checked4 : AcceptsUsing corners sharedCharacters (factor 0) data4 := by decide +kernel
def certificate4 : CheckedProposal 0 1 4 := ⟨data4,rfl,rfl,sharedCharacters,corners,checked4⟩

def data5 : Proposal := ⟨1,5,3969241976503,3782116154192,4156367798814,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 1 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨1,6,4132798264207,3941943401942,4323653126471,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 1 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨1,7,4302592052097,4111649163752,4493534940441,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 1 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨1,8,4472631922390,4285227130886,4660036713895,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 1 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨1,9,4636922920561,4456907161351,4816938679771,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 1 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨1,10,4789636918935,4621074399600,4958199438270,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 1 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨1,11,4925265573588,4772270842256,5078260304921,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 1 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨1,12,5038755938717,4904950597873,5172561279561,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 1 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨1,13,5125630881616,5014439711451,5236822051781,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 1 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨1,14,5182098044599,5096386290940,5267809798258,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 1 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨1,15,5205152280061,5147145683553,5263158876568,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 1 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 1
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate1
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 2
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate2
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 3
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate3
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 4
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate4
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 5
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate5
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 6
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate6
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 7
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate7
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 8
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate8
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 9
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate9
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 10
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate10
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 11
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate11
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 12
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate12
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 13
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate13
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 14
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate14
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 15
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate15
                              ·
                                exact none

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

end ABG4.R42SlopeReplayLeaves.G256R001C00
