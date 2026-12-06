module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C02

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data32 : Proposal := ⟨1,32,4667819405685,3911060559531,5424578251839,0,0⟩
theorem checked32 : AcceptsUsing corners sharedCharacters (factor 0) data32 := by decide +kernel
def certificate32 : CheckedProposal 0 1 32 := ⟨data32,rfl,rfl,sharedCharacters,corners,checked32⟩

def data33 : Proposal := ⟨1,33,5596229290378,4569343610544,6623114970212,0,0⟩
theorem checked33 : AcceptsUsing corners sharedCharacters (factor 0) data33 := by decide +kernel
def certificate33 : CheckedProposal 0 1 33 := ⟨data33,rfl,rfl,sharedCharacters,corners,checked33⟩

def data34 : Proposal := ⟨1,34,6873406989344,5534417806783,8212396171905,0,0⟩
theorem checked34 : AcceptsUsing corners sharedCharacters (factor 0) data34 := by decide +kernel
def certificate34 : CheckedProposal 0 1 34 := ⟨data34,rfl,rfl,sharedCharacters,corners,checked34⟩

def data35 : Proposal := ⟨1,35,8550779947952,6863298638755,10238261257149,0,0⟩
theorem checked35 : AcceptsUsing corners sharedCharacters (factor 0) data35 := by decide +kernel
def certificate35 : CheckedProposal 0 1 35 := ⟨data35,rfl,rfl,sharedCharacters,corners,checked35⟩

def data36 : Proposal := ⟨1,36,10670871091034,8608887048362,12732855133707,0,0⟩
theorem checked36 : AcceptsUsing corners sharedCharacters (factor 0) data36 := by decide +kernel
def certificate36 : CheckedProposal 0 1 36 := ⟨data36,rfl,rfl,sharedCharacters,corners,checked36⟩

def data37 : Proposal := ⟨1,37,13261391117219,10813544635379,15709237599059,0,0⟩
theorem checked37 : AcceptsUsing corners sharedCharacters (factor 0) data37 := by decide +kernel
def certificate37 : CheckedProposal 0 1 37 := ⟨data37,rfl,rfl,sharedCharacters,corners,checked37⟩

def data38 : Proposal := ⟨1,38,16330629570630,13502606835517,19158652305743,0,0⟩
theorem checked38 : AcceptsUsing corners sharedCharacters (factor 0) data38 := by decide +kernel
def certificate38 : CheckedProposal 0 1 38 := ⟨data38,rfl,rfl,sharedCharacters,corners,checked38⟩

def data39 : Proposal := ⟨1,39,19865724311391,16679790175033,23051658447749,0,0⟩
theorem checked39 : AcceptsUsing corners sharedCharacters (factor 0) data39 := by decide +kernel
def certificate39 : CheckedProposal 0 1 39 := ⟨data39,rfl,rfl,sharedCharacters,corners,checked39⟩

def data40 : Proposal := ⟨1,40,23834581891300,20326241648572,27342922134027,0,0⟩
theorem checked40 : AcceptsUsing corners sharedCharacters (factor 0) data40 := by decide +kernel
def certificate40 : CheckedProposal 0 1 40 := ⟨data40,rfl,rfl,sharedCharacters,corners,checked40⟩

def data41 : Proposal := ⟨1,41,28190913881812,24403736457587,31978091306037,0,0⟩
theorem checked41 : AcceptsUsing corners sharedCharacters (factor 0) data41 := by decide +kernel
def certificate41 : CheckedProposal 0 1 41 := ⟨data41,rfl,rfl,sharedCharacters,corners,checked41⟩

def data42 : Proposal := ⟨1,42,32880812723849,28860932500262,36900692947437,0,0⟩
theorem checked42 : AcceptsUsing corners sharedCharacters (factor 0) data42 := by decide +kernel
def certificate42 : CheckedProposal 0 1 42 := ⟨data42,rfl,rfl,sharedCharacters,corners,checked42⟩

def data43 : Proposal := ⟨1,43,37849080918271,33640646094816,42057515741727,0,0⟩
theorem checked43 : AcceptsUsing corners sharedCharacters (factor 0) data43 := by decide +kernel
def certificate43 : CheckedProposal 0 1 43 := ⟨data43,rfl,rfl,sharedCharacters,corners,checked43⟩

def data44 : Proposal := ⟨1,44,43044078545769,38686256637872,47401900453666,0,0⟩
theorem checked44 : AcceptsUsing corners sharedCharacters (factor 0) data44 := by decide +kernel
def certificate44 : CheckedProposal 0 1 44 := ⟨data44,rfl,rfl,sharedCharacters,corners,checked44⟩

def data45 : Proposal := ⟨1,45,48420663870434,43946195909565,52895131831302,0,0⟩
theorem checked45 : AcceptsUsing corners sharedCharacters (factor 0) data45 := by decide +kernel
def certificate45 : CheckedProposal 0 1 45 := ⟨data45,rfl,rfl,sharedCharacters,corners,checked45⟩

def data46 : Proposal := ⟨1,46,53941422243436,49376370738877,58506473747994,0,0⟩
theorem checked46 : AcceptsUsing corners sharedCharacters (factor 0) data46 := by decide +kernel
def certificate46 : CheckedProposal 0 1 46 := ⟨data46,rfl,rfl,sharedCharacters,corners,checked46⟩

def data47 : Proposal := ⟨1,47,59576659650835,54940913506678,64212405794991,0,0⟩
theorem checked47 : AcceptsUsing corners sharedCharacters (factor 0) data47 := by decide +kernel
def certificate47 : CheckedProposal 0 1 47 := ⟨data47,rfl,rfl,sharedCharacters,corners,checked47⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 32
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate32
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 33
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate33
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 34
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate34
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 35
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate35
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 36
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate36
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 37
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate37
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 38
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate38
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 39
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate39
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 40
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate40
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 41
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate41
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 42
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate42
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 43
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate43
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 44
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate44
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 45
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate45
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 46
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate46
                              ·
                                by_cases h : k = 0 ∧ i = 1 ∧ j = 47
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate47
                                ·
                                  exact none

#print axioms checked32
#print axioms checked33
#print axioms checked34
#print axioms checked35
#print axioms checked36
#print axioms checked37
#print axioms checked38
#print axioms checked39
#print axioms checked40
#print axioms checked41
#print axioms checked42
#print axioms checked43
#print axioms checked44
#print axioms checked45
#print axioms checked46
#print axioms checked47

end ABG4.R42SlopeReplayLeaves.G256R001C02
