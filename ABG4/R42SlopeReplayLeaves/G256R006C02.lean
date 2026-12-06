module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C02

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data32 : Proposal := ⟨6,32,8264544077373,6560361985062,9968726169685,0,0⟩
theorem checked32 : AcceptsUsing corners sharedCharacters (factor 0) data32 := by decide +kernel
def certificate32 : CheckedProposal 0 6 32 := ⟨data32,rfl,rfl,sharedCharacters,corners,checked32⟩

def data33 : Proposal := ⟨6,33,10284922700802,8202780816620,12367064584984,0,0⟩
theorem checked33 : AcceptsUsing corners sharedCharacters (factor 0) data33 := by decide +kernel
def certificate33 : CheckedProposal 0 6 33 := ⟨data33,rfl,rfl,sharedCharacters,corners,checked33⟩

def data34 : Proposal := ⟨6,34,12760196828459,10287401409615,15232992247303,0,0⟩
theorem checked34 : AcceptsUsing corners sharedCharacters (factor 0) data34 := by decide +kernel
def certificate34 : CheckedProposal 0 6 34 := ⟨data34,rfl,rfl,sharedCharacters,corners,checked34⟩

def data35 : Proposal := ⟨6,35,15701987159037,12842622020902,18561352297171,0,0⟩
theorem checked35 : AcceptsUsing corners sharedCharacters (factor 0) data35 := by decide +kernel
def certificate35 : CheckedProposal 0 6 35 := ⟨data35,rfl,rfl,sharedCharacters,corners,checked35⟩

def data36 : Proposal := ⟨6,36,19101945064409,15876798622529,22327091506290,0,0⟩
theorem checked36 : AcceptsUsing corners sharedCharacters (factor 0) data36 := by decide +kernel
def certificate36 : CheckedProposal 0 6 36 := ⟨data36,rfl,rfl,sharedCharacters,corners,checked36⟩

def data37 : Proposal := ⟨6,37,22932907358448,19376548106091,26489266610804,0,0⟩
theorem checked37 : AcceptsUsing corners sharedCharacters (factor 0) data37 := by decide +kernel
def certificate37 : CheckedProposal 0 6 37 := ⟨data37,rfl,rfl,sharedCharacters,corners,checked37⟩

def data38 : Proposal := ⟨6,38,27153114700995,23308970980686,30997258421304,0,0⟩
theorem checked38 : AcceptsUsing corners sharedCharacters (factor 0) data38 := by decide +kernel
def certificate38 : CheckedProposal 0 6 38 := ⟨data38,rfl,rfl,sharedCharacters,corners,checked38⟩

def data39 : Proposal := ⟨6,39,31712195127458,27627069958598,35797320296317,0,0⟩
theorem checked39 : AcceptsUsing corners sharedCharacters (factor 0) data39 := by decide +kernel
def certificate39 : CheckedProposal 0 6 39 := ⟨data39,rfl,rfl,sharedCharacters,corners,checked39⟩

def data40 : Proposal := ⟨6,40,36557257485059,32276585213974,40837929756144,0,0⟩
theorem checked40 : AcceptsUsing corners sharedCharacters (factor 0) data40 := by decide +kernel
def certificate40 : CheckedProposal 0 6 40 := ⟨data40,rfl,rfl,sharedCharacters,corners,checked40⟩

def data41 : Proposal := ⟨6,41,41637817924520,37202383146631,46073252702408,0,0⟩
theorem checked41 : AcceptsUsing corners sharedCharacters (factor 0) data41 := by decide +kernel
def certificate41 : CheckedProposal 0 6 41 := ⟨data41,rfl,rfl,sharedCharacters,corners,checked41⟩

def data42 : Proposal := ⟨6,42,46909000237206,42353215234946,51464785239465,0,0⟩
theorem checked42 : AcceptsUsing corners sharedCharacters (factor 0) data42 := by decide +kernel
def certificate42 : CheckedProposal 0 6 42 := ⟨data42,rfl,rfl,sharedCharacters,corners,checked42⟩

def data43 : Proposal := ⟨6,43,52333072896445,47684517718055,56981628074835,0,0⟩
theorem checked43 : AcceptsUsing corners sharedCharacters (factor 0) data43 := by decide +kernel
def certificate43 : CheckedProposal 0 6 43 := ⟨data43,rfl,rfl,sharedCharacters,corners,checked43⟩

def data44 : Proposal := ⟨6,44,57879715584234,53159517902623,62599913265845,0,0⟩
theorem checked44 : AcceptsUsing corners sharedCharacters (factor 0) data44 := by decide +kernel
def certificate44 : CheckedProposal 0 6 44 := ⟨data44,rfl,rfl,sharedCharacters,corners,checked44⟩

def data45 : Proposal := ⟨6,45,63525475936697,58749150494519,68301801378875,0,0⟩
theorem checked45 : AcceptsUsing corners sharedCharacters (factor 0) data45 := by decide +kernel
def certificate45 : CheckedProposal 0 6 45 := ⟨data45,rfl,rfl,sharedCharacters,corners,checked45⟩

def data46 : Proposal := ⟨6,46,69252800978636,64431275061007,74074326896265,0,0⟩
theorem checked46 : AcceptsUsing corners sharedCharacters (factor 0) data46 := by decide +kernel
def certificate46 : CheckedProposal 0 6 46 := ⟨data46,rfl,rfl,sharedCharacters,corners,checked46⟩

def data47 : Proposal := ⟨6,47,75048909109687,70189565795429,79908252423946,0,0⟩
theorem checked47 : AcceptsUsing corners sharedCharacters (factor 0) data47 := by decide +kernel
def certificate47 : CheckedProposal 0 6 47 := ⟨data47,rfl,rfl,sharedCharacters,corners,checked47⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 32
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate32
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 33
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate33
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 34
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate34
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 35
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate35
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 36
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate36
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 37
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate37
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 38
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate38
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 39
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate39
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 40
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate40
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 41
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate41
                    ·
                      by_cases h : k = 0 ∧ i = 6 ∧ j = 42
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate42
                      ·
                        by_cases h : k = 0 ∧ i = 6 ∧ j = 43
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate43
                        ·
                          by_cases h : k = 0 ∧ i = 6 ∧ j = 44
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate44
                          ·
                            by_cases h : k = 0 ∧ i = 6 ∧ j = 45
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate45
                            ·
                              by_cases h : k = 0 ∧ i = 6 ∧ j = 46
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate46
                              ·
                                by_cases h : k = 0 ∧ i = 6 ∧ j = 47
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

end ABG4.R42SlopeReplayLeaves.G256R006C02
