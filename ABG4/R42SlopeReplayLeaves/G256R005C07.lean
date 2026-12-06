module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R005C07

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data112 : Proposal := ⟨5,112,346898874688322,345920612378776,347877136997869,0,0⟩
theorem checked112 : AcceptsUsing corners sharedCharacters (factor 0) data112 := by decide +kernel
def certificate112 : CheckedProposal 0 5 112 := ⟨data112,rfl,rfl,sharedCharacters,corners,checked112⟩

def data113 : Proposal := ⟨5,113,347998564564999,347092195579051,348904933550947,0,0⟩
theorem checked113 : AcceptsUsing corners sharedCharacters (factor 0) data113 := by decide +kernel
def certificate113 : CheckedProposal 0 5 113 := ⟨data113,rfl,rfl,sharedCharacters,corners,checked113⟩

def data114 : Proposal := ⟨5,114,349007074986750,348172307862698,349841842110802,0,0⟩
theorem checked114 : AcceptsUsing corners sharedCharacters (factor 0) data114 := by decide +kernel
def certificate114 : CheckedProposal 0 5 114 := ⟨data114,rfl,rfl,sharedCharacters,corners,checked114⟩

def data115 : Proposal := ⟨5,115,349924767134633,349161335984433,350688198284832,0,0⟩
theorem checked115 : AcceptsUsing corners sharedCharacters (factor 0) data115 := by decide +kernel
def certificate115 : CheckedProposal 0 5 115 := ⟨data115,rfl,rfl,sharedCharacters,corners,checked115⟩

def data116 : Proposal := ⟨5,116,350751969467903,350059633886847,351444305048959,0,0⟩
theorem checked116 : AcceptsUsing corners sharedCharacters (factor 0) data116 := by decide +kernel
def certificate116 : CheckedProposal 0 5 116 := ⟨data116,rfl,rfl,sharedCharacters,corners,checked116⟩

def data117 : Proposal := ⟨5,117,351488977870548,350867522844711,352110432896386,0,0⟩
theorem checked117 : AcceptsUsing corners sharedCharacters (factor 0) data117 := by decide +kernel
def certificate117 : CheckedProposal 0 5 117 := ⟨data117,rfl,rfl,sharedCharacters,corners,checked117⟩

def data118 : Proposal := ⟨5,118,352136055796615,351585291612033,352686819981197,0,0⟩
theorem checked118 : AcceptsUsing corners sharedCharacters (factor 0) data118 := by decide +kernel
def certificate118 : CheckedProposal 0 5 118 := ⟨data118,rfl,rfl,sharedCharacters,corners,checked118⟩

def data119 : Proposal := ⟨5,119,352693434409858,352213196566779,353173672252937,0,0⟩
theorem checked119 : AcceptsUsing corners sharedCharacters (factor 0) data119 := by decide +kernel
def certificate119 : CheckedProposal 0 5 119 := ⟨data119,rfl,rfl,sharedCharacters,corners,checked119⟩

def data120 : Proposal := ⟨5,120,353161312713988,352751461848995,353571163578982,0,0⟩
theorem checked120 : AcceptsUsing corners sharedCharacters (factor 0) data120 := by decide +kernel
def certificate120 : CheckedProposal 0 5 120 := ⟨data120,rfl,rfl,sharedCharacters,corners,checked120⟩

def data121 : Proposal := ⟨5,121,353539857670398,353200279488743,353879435852053,0,0⟩
theorem checked121 : AcceptsUsing corners sharedCharacters (factor 0) data121 := by decide +kernel
def certificate121 : CheckedProposal 0 5 121 := ⟨data121,rfl,rfl,sharedCharacters,corners,checked121⟩

def data122 : Proposal := ⟨5,122,353829204300838,353559809520897,354098599080779,0,0⟩
theorem checked122 : AcceptsUsing corners sharedCharacters (factor 0) data122 := by decide +kernel
def certificate122 : CheckedProposal 0 5 122 := ⟨data122,rfl,rfl,sharedCharacters,corners,checked122⟩

def data123 : Proposal := ⟨5,123,354029455773010,353830180084397,354228731461623,0,0⟩
theorem checked123 : AcceptsUsing corners sharedCharacters (factor 0) data123 := by decide +kernel
def certificate123 : CheckedProposal 0 5 123 := ⟨data123,rfl,rfl,sharedCharacters,corners,checked123⟩

def data124 : Proposal := ⟨5,124,354140683467472,354011487504012,354269879430931,0,0⟩
theorem checked124 : AcceptsUsing corners sharedCharacters (factor 0) data124 := by decide +kernel
def certificate124 : CheckedProposal 0 5 124 := ⟨data124,rfl,rfl,sharedCharacters,corners,checked124⟩

def data125 : Proposal := ⟨5,125,354162927024689,354080440964838,354245413084540,0,0⟩
theorem checked125 : AcceptsUsing corners sharedCharacters (factor 0) data125 := by decide +kernel
def certificate125 : CheckedProposal 0 5 125 := ⟨data125,rfl,rfl,sharedCharacters,corners,checked125⟩

def data126 : Proposal := ⟨5,126,354096194371429,353990352151532,354202036591325,0,0⟩
theorem checked126 : AcceptsUsing corners sharedCharacters (factor 0) data126 := by decide +kernel
def certificate126 : CheckedProposal 0 5 126 := ⟨data126,rfl,rfl,sharedCharacters,corners,checked126⟩

def data127 : Proposal := ⟨5,127,353940461726062,353810541640081,354070381812043,0,0⟩
theorem checked127 : AcceptsUsing corners sharedCharacters (factor 0) data127 := by decide +kernel
def certificate127 : CheckedProposal 0 5 127 := ⟨data127,rfl,rfl,sharedCharacters,corners,checked127⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 5 ∧ j = 112
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate112
  ·
    by_cases h : k = 0 ∧ i = 5 ∧ j = 113
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate113
    ·
      by_cases h : k = 0 ∧ i = 5 ∧ j = 114
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate114
      ·
        by_cases h : k = 0 ∧ i = 5 ∧ j = 115
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate115
        ·
          by_cases h : k = 0 ∧ i = 5 ∧ j = 116
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate116
          ·
            by_cases h : k = 0 ∧ i = 5 ∧ j = 117
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate117
            ·
              by_cases h : k = 0 ∧ i = 5 ∧ j = 118
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate118
              ·
                by_cases h : k = 0 ∧ i = 5 ∧ j = 119
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate119
                ·
                  by_cases h : k = 0 ∧ i = 5 ∧ j = 120
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate120
                  ·
                    by_cases h : k = 0 ∧ i = 5 ∧ j = 121
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate121
                    ·
                      by_cases h : k = 0 ∧ i = 5 ∧ j = 122
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate122
                      ·
                        by_cases h : k = 0 ∧ i = 5 ∧ j = 123
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate123
                        ·
                          by_cases h : k = 0 ∧ i = 5 ∧ j = 124
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate124
                          ·
                            by_cases h : k = 0 ∧ i = 5 ∧ j = 125
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate125
                            ·
                              by_cases h : k = 0 ∧ i = 5 ∧ j = 126
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate126
                              ·
                                by_cases h : k = 0 ∧ i = 5 ∧ j = 127
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate127
                                ·
                                  exact none

#print axioms checked112
#print axioms checked113
#print axioms checked114
#print axioms checked115
#print axioms checked116
#print axioms checked117
#print axioms checked118
#print axioms checked119
#print axioms checked120
#print axioms checked121
#print axioms checked122
#print axioms checked123
#print axioms checked124
#print axioms checked125
#print axioms checked126
#print axioms checked127

end ABG4.R42SlopeReplayLeaves.G256R005C07
