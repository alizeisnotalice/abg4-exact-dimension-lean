module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C06

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data96 : Proposal := ⟨8,96,320866508333020,318765670876127,322967345789914,0,0⟩
theorem checked96 : AcceptsUsing corners sharedCharacters (factor 0) data96 := by decide +kernel
def certificate96 : CheckedProposal 0 8 96 := ⟨data96,rfl,rfl,sharedCharacters,corners,checked96⟩

def data97 : Proposal := ⟨8,97,323342341743211,321320970330498,325363713155924,0,0⟩
theorem checked97 : AcceptsUsing corners sharedCharacters (factor 0) data97 := by decide +kernel
def certificate97 : CheckedProposal 0 8 97 := ⟨data97,rfl,rfl,sharedCharacters,corners,checked97⟩

def data98 : Proposal := ⟨8,98,325718352146849,323775766995132,327660937298566,0,0⟩
theorem checked98 : AcceptsUsing corners sharedCharacters (factor 0) data98 := by decide +kernel
def certificate98 : CheckedProposal 0 8 98 := ⟨data98,rfl,rfl,sharedCharacters,corners,checked98⟩

def data99 : Proposal := ⟨8,99,327995366847854,326130909904006,329859823791703,0,0⟩
theorem checked99 : AcceptsUsing corners sharedCharacters (factor 0) data99 := by decide +kernel
def certificate99 : CheckedProposal 0 8 99 := ⟨data99,rfl,rfl,sharedCharacters,corners,checked99⟩

def data100 : Proposal := ⟨8,100,330174184238659,328387220321052,331961148156266,0,0⟩
theorem checked100 : AcceptsUsing corners sharedCharacters (factor 0) data100 := by decide +kernel
def certificate100 : CheckedProposal 0 8 100 := ⟨data100,rfl,rfl,sharedCharacters,corners,checked100⟩

def data101 : Proposal := ⟨8,101,332255572586406,330545490290967,333965654881845,0,0⟩
theorem checked101 : AcceptsUsing corners sharedCharacters (factor 0) data101 := by decide +kernel
def certificate101 : CheckedProposal 0 8 101 := ⟨data101,rfl,rfl,sharedCharacters,corners,checked101⟩

def data102 : Proposal := ⟨8,102,334240269084745,332606481492548,335874056676943,0,0⟩
theorem checked102 : AcceptsUsing corners sharedCharacters (factor 0) data102 := by decide +kernel
def certificate102 : CheckedProposal 0 8 102 := ⟨data102,rfl,rfl,sharedCharacters,corners,checked102⟩

def data103 : Proposal := ⟨8,103,336128979128390,334570924346622,337687033910158,0,0⟩
theorem checked103 : AcceptsUsing corners sharedCharacters (factor 0) data103 := by decide +kernel
def certificate103 : CheckedProposal 0 8 103 := ⟨data103,rfl,rfl,sharedCharacters,corners,checked103⟩

def data104 : Proposal := ⟨8,104,337922375773594,336439517337312,339405234209875,0,0⟩
theorem checked104 : AcceptsUsing corners sharedCharacters (factor 0) data104 := by decide +kernel
def certificate104 : CheckedProposal 0 8 104 := ⟨data104,rfl,rfl,sharedCharacters,corners,checked104⟩

def data105 : Proposal := ⟨8,105,339621099352894,338212926511153,341029272194635,0,0⟩
theorem checked105 : AcceptsUsing corners sharedCharacters (factor 0) data105 := by decide +kernel
def certificate105 : CheckedProposal 0 8 105 := ⟨data105,rfl,rfl,sharedCharacters,corners,checked105⟩

def data106 : Proposal := ⟨8,106,341225757216987,339891785123612,342559729310362,0,0⟩
theorem checked106 : AcceptsUsing corners sharedCharacters (factor 0) data106 := by decide +kernel
def certificate106 : CheckedProposal 0 8 106 := ⟨data106,rfl,rfl,sharedCharacters,corners,checked106⟩

def data107 : Proposal := ⟨8,107,342736923580419,341476693406864,343997153753974,0,0⟩
theorem checked107 : AcceptsUsing corners sharedCharacters (factor 0) data107 := by decide +kernel
def certificate107 : CheckedProposal 0 8 107 := ⟨data107,rfl,rfl,sharedCharacters,corners,checked107⟩

def data108 : Proposal := ⟨8,108,344155139451146,342968218436382,345342060465910,0,0⟩
theorem checked108 : AcceptsUsing corners sharedCharacters (factor 0) data108 := by decide +kernel
def certificate108 : CheckedProposal 0 8 108 := ⟨data108,rfl,rfl,sharedCharacters,corners,checked108⟩

def data109 : Proposal := ⟨8,109,345480912626862,344366894077149,346594931176575,0,0⟩
theorem checked109 : AcceptsUsing corners sharedCharacters (factor 0) data109 := by decide +kernel
def certificate109 : CheckedProposal 0 8 109 := ⟨data109,rfl,rfl,sharedCharacters,corners,checked109⟩

def data110 : Proposal := ⟨8,110,346714717743466,345673178536255,347756256950677,0,0⟩
theorem checked110 : AcceptsUsing corners sharedCharacters (factor 0) data110 := by decide +kernel
def certificate110 : CheckedProposal 0 8 110 := ⟨data110,rfl,rfl,sharedCharacters,corners,checked110⟩

def data111 : Proposal := ⟨8,111,347856996363169,346887548548606,348826444177732,0,0⟩
theorem checked111 : AcceptsUsing corners sharedCharacters (factor 0) data111 := by decide +kernel
def certificate111 : CheckedProposal 0 8 111 := ⟨data111,rfl,rfl,sharedCharacters,corners,checked111⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 96
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate96
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 97
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate97
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 98
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate98
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 99
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate99
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 100
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate100
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 101
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate101
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 102
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate102
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 103
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate103
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 104
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate104
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 105
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate105
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 106
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate106
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 107
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate107
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 108
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate108
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 109
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate109
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 110
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate110
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 111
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

end ABG4.R42SlopeReplayLeaves.G256R008C06
