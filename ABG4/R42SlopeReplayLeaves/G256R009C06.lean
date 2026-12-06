module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C06

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data96 : Proposal := ⟨9,96,322317836158441,320247457340420,324388214976462,0,0⟩
theorem checked96 : AcceptsUsing corners sharedCharacters (factor 0) data96 := by decide +kernel
def certificate96 : CheckedProposal 0 9 96 := ⟨data96,rfl,rfl,sharedCharacters,corners,checked96⟩

def data97 : Proposal := ⟨9,97,324740701160172,322749534368210,326731867952133,0,0⟩
theorem checked97 : AcceptsUsing corners sharedCharacters (factor 0) data97 := by decide +kernel
def certificate97 : CheckedProposal 0 9 97 := ⟨data97,rfl,rfl,sharedCharacters,corners,checked97⟩

def data98 : Proposal := ⟨9,98,327064284067928,325151652584521,328976915551336,0,0⟩
theorem checked98 : AcceptsUsing corners sharedCharacters (factor 0) data98 := by decide +kernel
def certificate98 : CheckedProposal 0 9 98 := ⟨data98,rfl,rfl,sharedCharacters,corners,checked98⟩

def data99 : Proposal := ⟨9,99,329289397144928,327454646792346,331124147497509,0,0⟩
theorem checked99 : AcceptsUsing corners sharedCharacters (factor 0) data99 := by decide +kernel
def certificate99 : CheckedProposal 0 9 99 := ⟨data99,rfl,rfl,sharedCharacters,corners,checked99⟩

def data100 : Proposal := ⟨9,100,331416822989726,329659323127715,333174322851738,0,0⟩
theorem checked100 : AcceptsUsing corners sharedCharacters (factor 0) data100 := by decide +kernel
def certificate100 : CheckedProposal 0 9 100 := ⟨data100,rfl,rfl,sharedCharacters,corners,checked100⟩

def data101 : Proposal := ⟨9,101,333447313487100,331766457795979,335128169178220,0,0⟩
theorem checked101 : AcceptsUsing corners sharedCharacters (factor 0) data101 := by decide +kernel
def certificate101 : CheckedProposal 0 9 101 := ⟨data101,rfl,rfl,sharedCharacters,corners,checked101⟩

def data102 : Proposal := ⟨9,102,335381588998991,333776796082307,336986381915676,0,0⟩
theorem checked102 : AcceptsUsing corners sharedCharacters (factor 0) data102 := by decide +kernel
def certificate102 : CheckedProposal 0 9 102 := ⟨data102,rfl,rfl,sharedCharacters,corners,checked102⟩

def data103 : Proposal := ⟨9,103,337220337756190,335691051592308,338749623920072,0,0⟩
theorem checked103 : AcceptsUsing corners sharedCharacters (factor 0) data103 := by decide +kernel
def certificate103 : CheckedProposal 0 9 103 := ⟨data103,rfl,rfl,sharedCharacters,corners,checked103⟩

def data104 : Proposal := ⟨9,104,338964215416930,337509905684874,340418525148985,0,0⟩
theorem checked104 : AcceptsUsing corners sharedCharacters (factor 0) data104 := by decide +kernel
def certificate104 : CheckedProposal 0 9 104 := ⟨data104,rfl,rfl,sharedCharacters,corners,checked104⟩

def data105 : Proposal := ⟨9,105,340613844763402,339234007064677,341993682462127,0,0⟩
theorem checked105 : AcceptsUsing corners sharedCharacters (factor 0) data105 := by decide +kernel
def certificate105 : CheckedProposal 0 9 105 := ⟨data105,rfl,rfl,sharedCharacters,corners,checked105⟩

def data106 : Proposal := ⟨9,106,342169815511305,340863971506391,343475659516219,0,0⟩
theorem checked106 : AcceptsUsing corners sharedCharacters (factor 0) data106 := by decide +kernel
def certificate106 : CheckedProposal 0 9 106 := ⟨data106,rfl,rfl,sharedCharacters,corners,checked106⟩

def data107 : Proposal := ⟨9,107,343632684211107,342400381686680,344864986735534,0,0⟩
theorem checked107 : AcceptsUsing corners sharedCharacters (factor 0) data107 := by decide +kernel
def certificate107 : CheckedProposal 0 9 107 := ⟨data107,rfl,rfl,sharedCharacters,corners,checked107⟩

def data108 : Proposal := ⟨9,108,345002974222762,343843787103394,346162161342130,0,0⟩
theorem checked108 : AcceptsUsing corners sharedCharacters (factor 0) data108 := by decide +kernel
def certificate108 : CheckedProposal 0 9 108 := ⟨data108,rfl,rfl,sharedCharacters,corners,checked108⟩

def data109 : Proposal := ⟨9,109,346281175748260,345194702046695,347367649449826,0,0⟩
theorem checked109 : AcceptsUsing corners sharedCharacters (factor 0) data109 := by decide +kernel
def certificate109 : CheckedProposal 0 9 109 := ⟨data109,rfl,rfl,sharedCharacters,corners,checked109⟩

def data110 : Proposal := ⟨9,110,347467745908650,346453534391639,348481957425661,0,0⟩
theorem checked110 : AcceptsUsing corners sharedCharacters (factor 0) data110 := by decide +kernel
def certificate110 : CheckedProposal 0 9 110 := ⟨data110,rfl,rfl,sharedCharacters,corners,checked110⟩

def data111 : Proposal := ⟨9,111,348563108854122,347620817903241,349505399805002,0,0⟩
theorem checked111 : AcceptsUsing corners sharedCharacters (factor 0) data111 := by decide +kernel
def certificate111 : CheckedProposal 0 9 111 := ⟨data111,rfl,rfl,sharedCharacters,corners,checked111⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 96
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate96
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 97
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate97
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 98
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate98
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 99
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate99
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 100
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate100
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 101
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate101
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 102
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate102
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 103
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate103
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 104
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate104
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 105
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate105
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 106
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate106
                      ·
                        by_cases h : k = 0 ∧ i = 9 ∧ j = 107
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate107
                        ·
                          by_cases h : k = 0 ∧ i = 9 ∧ j = 108
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate108
                          ·
                            by_cases h : k = 0 ∧ i = 9 ∧ j = 109
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate109
                            ·
                              by_cases h : k = 0 ∧ i = 9 ∧ j = 110
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate110
                              ·
                                by_cases h : k = 0 ∧ i = 9 ∧ j = 111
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

end ABG4.R42SlopeReplayLeaves.G256R009C06
