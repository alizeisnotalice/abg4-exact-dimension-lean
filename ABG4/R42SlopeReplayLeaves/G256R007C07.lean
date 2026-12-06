module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C07

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data112 : Proposal := ⟨7,112,348243428286072,347318816775930,349168039796213,0,0⟩
theorem checked112 : AcceptsUsing corners sharedCharacters (factor 0) data112 := by decide +kernel
def certificate112 : CheckedProposal 0 7 112 := ⟨data112,rfl,rfl,sharedCharacters,corners,checked112⟩

def data113 : Proposal := ⟨7,113,349250231456246,348397240765908,350103222146584,0,0⟩
theorem checked113 : AcceptsUsing corners sharedCharacters (factor 0) data113 := by decide +kernel
def certificate113 : CheckedProposal 0 7 113 := ⟨data113,rfl,rfl,sharedCharacters,corners,checked113⟩

def data114 : Proposal := ⟨7,114,350166371730405,349384723861637,350948019599172,0,0⟩
theorem checked114 : AcceptsUsing corners sharedCharacters (factor 0) data114 := by decide +kernel
def certificate114 : CheckedProposal 0 7 114 := ⟨data114,rfl,rfl,sharedCharacters,corners,checked114⟩

def data115 : Proposal := ⟨7,115,350992176583952,350281619045347,351702734122557,0,0⟩
theorem checked115 : AcceptsUsing corners sharedCharacters (factor 0) data115 := by decide +kernel
def certificate115 : CheckedProposal 0 7 115 := ⟨data115,rfl,rfl,sharedCharacters,corners,checked115⟩

def data116 : Proposal := ⟨7,116,351727940999279,351088246701156,352367635297401,0,0⟩
theorem checked116 : AcceptsUsing corners sharedCharacters (factor 0) data116 := by decide +kernel
def certificate116 : CheckedProposal 0 7 116 := ⟨data116,rfl,rfl,sharedCharacters,corners,checked116⟩

def data117 : Proposal := ⟨7,117,352373927615729,351804894767108,352942960464349,0,0⟩
theorem checked117 : AcceptsUsing corners sharedCharacters (factor 0) data117 := by decide +kernel
def certificate117 : CheckedProposal 0 7 117 := ⟨data117,rfl,rfl,sharedCharacters,corners,checked117⟩

def data118 : Proposal := ⟨7,118,352930366873157,352431818884106,353428914862207,0,0⟩
theorem checked118 : AcceptsUsing corners sharedCharacters (factor 0) data118 := by decide +kernel
def certificate118 : CheckedProposal 0 7 118 := ⟨data118,rfl,rfl,sharedCharacters,corners,checked118⟩

def data119 : Proposal := ⟨7,119,353397457145432,352969242537580,353825671753283,0,0⟩
theorem checked119 : AcceptsUsing corners sharedCharacters (factor 0) data119 := by decide +kernel
def certificate119 : CheckedProposal 0 7 119 := ⟨data119,rfl,rfl,sharedCharacters,corners,checked119⟩

def data120 : Proposal := ⟨7,120,353775364860849,353417357188383,354133372533315,0,0⟩
theorem checked120 : AcceptsUsing corners sharedCharacters (factor 0) data120 := by decide +kernel
def certificate120 : CheckedProposal 0 7 120 := ⟨data120,rfl,rfl,sharedCharacters,corners,checked120⟩

def data121 : Proposal := ⟨7,121,354064224606972,353776322390009,354352126823935,0,0⟩
theorem checked121 : AcceptsUsing corners sharedCharacters (factor 0) data121 := by decide +kernel
def certificate121 : CheckedProposal 0 7 121 := ⟨data121,rfl,rfl,sharedCharacters,corners,checked121⟩

def data122 : Proposal := ⟨7,122,354264139217914,354046265889796,354482012546032,0,0⟩
theorem checked122 : AcceptsUsing corners sharedCharacters (factor 0) data122 := by decide +kernel
def certificate122 : CheckedProposal 0 7 122 := ⟨data122,rfl,rfl,sharedCharacters,corners,checked122⟩

def data123 : Proposal := ⟨7,123,354375179842507,354227283712208,354523075972806,0,0⟩
theorem checked123 : AcceptsUsing corners sharedCharacters (factor 0) data123 := by decide +kernel
def certificate123 : CheckedProposal 0 7 123 := ⟨data123,rfl,rfl,sharedCharacters,corners,checked123⟩

def data124 : Proposal := ⟨7,124,354397385992207,354296124111204,354498647873210,0,0⟩
theorem checked124 : AcceptsUsing corners sharedCharacters (factor 0) data124 := by decide +kernel
def certificate124 : CheckedProposal 0 7 124 := ⟨data124,rfl,rfl,sharedCharacters,corners,checked124⟩

def data125 : Proposal := ⟨7,125,354330765567956,354206177244117,354455353891795,0,0⟩
theorem checked125 : AcceptsUsing corners sharedCharacters (factor 0) data125 := by decide +kernel
def certificate125 : CheckedProposal 0 7 125 := ⟨data125,rfl,rfl,sharedCharacters,corners,checked125⟩

def data126 : Proposal := ⟨7,126,354175294865578,354027361486233,354323228244922,0,0⟩
theorem checked126 : AcceptsUsing corners sharedCharacters (factor 0) data126 := by decide +kernel
def certificate126 : CheckedProposal 0 7 126 := ⟨data126,rfl,rfl,sharedCharacters,corners,checked126⟩

def data127 : Proposal := ⟨7,127,353930918559614,353750338658587,354111498460641,0,0⟩
theorem checked127 : AcceptsUsing corners sharedCharacters (factor 0) data127 := by decide +kernel
def certificate127 : CheckedProposal 0 7 127 := ⟨data127,rfl,rfl,sharedCharacters,corners,checked127⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 112
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate112
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 113
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate113
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 114
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate114
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 115
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate115
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 116
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate116
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 117
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate117
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 118
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate118
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 119
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate119
                ·
                  by_cases h : k = 0 ∧ i = 7 ∧ j = 120
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate120
                  ·
                    by_cases h : k = 0 ∧ i = 7 ∧ j = 121
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate121
                    ·
                      by_cases h : k = 0 ∧ i = 7 ∧ j = 122
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate122
                      ·
                        by_cases h : k = 0 ∧ i = 7 ∧ j = 123
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate123
                        ·
                          by_cases h : k = 0 ∧ i = 7 ∧ j = 124
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate124
                          ·
                            by_cases h : k = 0 ∧ i = 7 ∧ j = 125
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate125
                            ·
                              by_cases h : k = 0 ∧ i = 7 ∧ j = 126
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate126
                              ·
                                by_cases h : k = 0 ∧ i = 7 ∧ j = 127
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

end ABG4.R42SlopeReplayLeaves.G256R007C07
