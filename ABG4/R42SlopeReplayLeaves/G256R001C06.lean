module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C06

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data96 : Proposal := ⟨1,96,310572382528650,308264561082805,312880203974494,0,0⟩
theorem checked96 : AcceptsUsing corners sharedCharacters (factor 0) data96 := by decide +kernel
def certificate96 : CheckedProposal 0 1 96 := ⟨data96,rfl,rfl,sharedCharacters,corners,checked96⟩

def data97 : Proposal := ⟨1,97,313417571541051,311190694186509,315644448895592,0,0⟩
theorem checked97 : AcceptsUsing corners sharedCharacters (factor 0) data97 := by decide +kernel
def certificate97 : CheckedProposal 0 1 97 := ⟨data97,rfl,rfl,sharedCharacters,corners,checked97⟩

def data98 : Proposal := ⟨1,98,316159378152552,314012755651344,318306000653760,0,0⟩
theorem checked98 : AcceptsUsing corners sharedCharacters (factor 0) data98 := by decide +kernel
def certificate98 : CheckedProposal 0 1 98 := ⟨data98,rfl,rfl,sharedCharacters,corners,checked98⟩

def data99 : Proposal := ⟨1,99,318798714338415,316731671660881,320865757015949,0,0⟩
theorem checked99 : AcceptsUsing corners sharedCharacters (factor 0) data99 := by decide +kernel
def certificate99 : CheckedProposal 0 1 99 := ⟨data99,rfl,rfl,sharedCharacters,corners,checked99⟩

def data100 : Proposal := ⟨1,100,321336471435233,319348350160896,323324592709570,0,0⟩
theorem checked100 : AcceptsUsing corners sharedCharacters (factor 0) data100 := by decide +kernel
def certificate100 : CheckedProposal 0 1 100 := ⟨data100,rfl,rfl,sharedCharacters,corners,checked100⟩

def data101 : Proposal := ⟨1,101,323773517368946,321863677670567,325683357067325,0,0⟩
theorem checked101 : AcceptsUsing corners sharedCharacters (factor 0) data101 := by decide +kernel
def certificate101 : CheckedProposal 0 1 101 := ⟨data101,rfl,rfl,sharedCharacters,corners,checked101⟩

def data102 : Proposal := ⟨1,102,326110694381262,324278516653245,327942872109280,0,0⟩
theorem checked102 : AcceptsUsing corners sharedCharacters (factor 0) data102 := by decide +kernel
def certificate102 : CheckedProposal 0 1 102 := ⟨data102,rfl,rfl,sharedCharacters,corners,checked102⟩

def data103 : Proposal := ⟨1,103,328348817180320,326593703364476,330103930996165,0,0⟩
theorem checked103 : AcceptsUsing corners sharedCharacters (factor 0) data103 := by decide +kernel
def certificate103 : CheckedProposal 0 1 103 := ⟨data103,rfl,rfl,sharedCharacters,corners,checked103⟩

def data104 : Proposal := ⟨1,104,330488671451398,328810046105952,332167296796845,0,0⟩
theorem checked104 : AcceptsUsing corners sharedCharacters (factor 0) data104 := by decide +kernel
def certificate104 : CheckedProposal 0 1 104 := ⟨data104,rfl,rfl,sharedCharacters,corners,checked104⟩

def data105 : Proposal := ⟨1,105,332531012672228,330928323823718,334133701520739,0,0⟩
theorem checked105 : AcceptsUsing corners sharedCharacters (factor 0) data105 := by decide +kernel
def certificate105 : CheckedProposal 0 1 105 := ⟨data105,rfl,rfl,sharedCharacters,corners,checked105⟩

def data106 : Proposal := ⟨1,106,334476565185078,332949284997363,336003845372793,0,0⟩
theorem checked106 : AcceptsUsing corners sharedCharacters (factor 0) data106 := by decide +kernel
def certificate106 : CheckedProposal 0 1 106 := ⟨data106,rfl,rfl,sharedCharacters,corners,checked106⟩

def data107 : Proposal := ⟨1,107,336326021484360,334873646774265,337778396194454,0,0⟩
theorem checked107 : AcceptsUsing corners sharedCharacters (factor 0) data107 := by decide +kernel
def certificate107 : CheckedProposal 0 1 107 := ⟨data107,rfl,rfl,sharedCharacters,corners,checked107⟩

def data108 : Proposal := ⟨1,108,338080041684277,336702094309289,339457989059266,0,0⟩
theorem checked108 : AcceptsUsing corners sharedCharacters (factor 0) data108 := by decide +kernel
def certificate108 : CheckedProposal 0 1 108 := ⟨data108,rfl,rfl,sharedCharacters,corners,checked108⟩

def data109 : Proposal := ⟨1,109,339739253135967,338435280275874,341043225996059,0,0⟩
theorem checked109 : AcceptsUsing corners sharedCharacters (factor 0) data109 := by decide +kernel
def certificate109 : CheckedProposal 0 1 109 := ⟨data109,rfl,rfl,sharedCharacters,corners,checked109⟩

def data110 : Proposal := ⟨1,110,341304250167888,340073824519204,342534675816572,0,0⟩
theorem checked110 : AcceptsUsing corners sharedCharacters (factor 0) data110 := by decide +kernel
def certificate110 : CheckedProposal 0 1 110 := ⟨data110,rfl,rfl,sharedCharacters,corners,checked110⟩

def data111 : Proposal := ⟨1,111,342775593926920,341618313826252,343932874027589,0,0⟩
theorem checked111 : AcceptsUsing corners sharedCharacters (factor 0) data111 := by decide +kernel
def certificate111 : CheckedProposal 0 1 111 := ⟨data111,rfl,rfl,sharedCharacters,corners,checked111⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 96
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate96
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 97
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate97
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 98
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate98
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 99
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate99
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 100
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate100
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 101
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate101
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 102
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate102
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 103
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate103
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 104
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate104
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 105
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate105
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 106
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate106
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 107
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate107
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 108
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate108
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 109
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate109
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 110
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate110
                              ·
                                by_cases h : k = 0 ∧ i = 1 ∧ j = 111
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate111
                                ·
                                  exact none

#print axioms checked96
#print axioms checked97
#print axioms checked98
#print axioms checked99
#print axioms checked100
#print axioms checked101
#print axioms checked102
#print axioms checked103
#print axioms checked104
#print axioms checked105
#print axioms checked106
#print axioms checked107
#print axioms checked108
#print axioms checked109
#print axioms checked110
#print axioms checked111

end ABG4.R42SlopeReplayLeaves.G256R001C06
