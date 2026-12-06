module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C02

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data32 : Proposal := ⟨12,32,18727196097130,15453790946528,22000601247732,0,0⟩
theorem checked32 : AcceptsUsing corners sharedCharacters (factor 0) data32 := by decide +kernel
def certificate32 : CheckedProposal 0 12 32 := ⟨data32,rfl,rfl,sharedCharacters,corners,checked32⟩

def data33 : Proposal := ⟨12,33,22367348554082,18768632090436,25966065017727,0,0⟩
theorem checked33 : AcceptsUsing corners sharedCharacters (factor 0) data33 := by decide +kernel
def certificate33 : CheckedProposal 0 12 33 := ⟨data33,rfl,rfl,sharedCharacters,corners,checked33⟩

def data34 : Proposal := ⟨12,34,26377323590311,22494192053124,30260455127498,0,0⟩
theorem checked34 : AcceptsUsing corners sharedCharacters (factor 0) data34 := by decide +kernel
def certificate34 : CheckedProposal 0 12 34 := ⟨data34,rfl,rfl,sharedCharacters,corners,checked34⟩

def data35 : Proposal := ⟨12,35,30713951612160,26590822699209,34837080525111,0,0⟩
theorem checked35 : AcceptsUsing corners sharedCharacters (factor 0) data35 := by decide +kernel
def certificate35 : CheckedProposal 0 12 35 := ⟨data35,rfl,rfl,sharedCharacters,corners,checked35⟩

def data36 : Proposal := ⟨12,36,35330989072323,31011453823829,39650524320818,0,0⟩
theorem checked36 : AcceptsUsing corners sharedCharacters (factor 0) data36 := by decide +kernel
def certificate36 : CheckedProposal 0 12 36 := ⟨data36,rfl,rfl,sharedCharacters,corners,checked36⟩

def data37 : Proposal := ⟨12,37,40183438975190,35707106673770,44659771276609,0,0⟩
theorem checked37 : AcceptsUsing corners sharedCharacters (factor 0) data37 := by decide +kernel
def certificate37 : CheckedProposal 0 12 37 := ⟨data37,rfl,rfl,sharedCharacters,corners,checked37⟩

def data38 : Proposal := ⟨12,38,45230553405888,40631251534644,49829855277132,0,0⟩
theorem checked38 : AcceptsUsing corners sharedCharacters (factor 0) data38 := by decide +kernel
def certificate38 : CheckedProposal 0 12 38 := ⟨data38,rfl,rfl,sharedCharacters,corners,checked38⟩

def data39 : Proposal := ⟨12,39,50437466607785,45742602242212,55132330973358,0,0⟩
theorem checked39 : AcceptsUsing corners sharedCharacters (factor 0) data39 := by decide +kernel
def certificate39 : CheckedProposal 0 12 39 := ⟨data39,rfl,rfl,sharedCharacters,corners,checked39⟩

def data40 : Proposal := ⟨12,40,55775708385402,51006451774641,60544964996162,0,0⟩
theorem checked40 : AcceptsUsing corners sharedCharacters (factor 0) data40 := by decide +kernel
def certificate40 : CheckedProposal 0 12 40 := ⟨data40,rfl,rfl,sharedCharacters,corners,checked40⟩

def data41 : Proposal := ⟨12,41,61222946927078,56394904639542,66050989214613,0,0⟩
theorem checked41 : AcceptsUsing corners sharedCharacters (factor 0) data41 := by decide +kernel
def certificate41 : CheckedProposal 0 12 41 := ⟨data41,rfl,rfl,sharedCharacters,corners,checked41⟩

def data42 : Proposal := ⟨12,42,66762280436972,61886402018946,71638158854998,0,0⟩
theorem checked42 : AcceptsUsing corners sharedCharacters (factor 0) data42 := by decide +kernel
def certificate42 : CheckedProposal 0 12 42 := ⟨data42,rfl,rfl,sharedCharacters,corners,checked42⟩

def data43 : Proposal := ⟨12,43,72381315807089,67464865672231,77297765941947,0,0⟩
theorem checked43 : AcceptsUsing corners sharedCharacters (factor 0) data43 := by decide +kernel
def certificate43 : CheckedProposal 0 12 43 := ⟨data43,rfl,rfl,sharedCharacters,corners,checked43⟩

def data44 : Proposal := ⟨12,44,78071189199333,73118686671298,83023691727368,0,0⟩
theorem checked44 : AcceptsUsing corners sharedCharacters (factor 0) data44 := by decide +kernel
def certificate44 : CheckedProposal 0 12 44 := ⟨data44,rfl,rfl,sharedCharacters,corners,checked44⟩

def data45 : Proposal := ⟨12,45,83825618733132,78839697096969,88811540369295,0,0⟩
theorem checked45 : AcceptsUsing corners sharedCharacters (factor 0) data45 := by decide +kernel
def certificate45 : CheckedProposal 0 12 45 := ⟨data45,rfl,rfl,sharedCharacters,corners,checked45⟩

def data46 : Proposal := ⟨12,46,89640036974202,84622200244874,94657873703529,0,0⟩
theorem checked46 : AcceptsUsing corners sharedCharacters (factor 0) data46 := by decide +kernel
def certificate46 : CheckedProposal 0 12 46 := ⟨data46,rfl,rfl,sharedCharacters,corners,checked46⟩

def data47 : Proposal := ⟨12,47,95510826525538,90462096464278,100559556586798,0,0⟩
theorem checked47 : AcceptsUsing corners sharedCharacters (factor 0) data47 := by decide +kernel
def certificate47 : CheckedProposal 0 12 47 := ⟨data47,rfl,rfl,sharedCharacters,corners,checked47⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 32
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate32
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 33
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate33
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 34
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate34
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 35
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate35
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 36
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate36
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 37
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate37
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 38
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate38
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 39
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate39
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 40
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate40
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 41
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate41
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 42
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate42
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 43
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate43
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 44
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate44
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 45
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate45
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 46
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate46
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 47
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

end ABG4.R42SlopeReplayLeaves.G256R012C02
