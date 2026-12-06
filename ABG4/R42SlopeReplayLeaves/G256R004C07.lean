module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C07

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data112 : Proposal := ⟨4,112,346219357514978,345214394904525,347224320125431,0,0⟩
theorem checked112 : AcceptsUsing corners sharedCharacters (factor 0) data112 := by decide +kernel
def certificate112 : CheckedProposal 0 4 112 := ⟨data112,rfl,rfl,sharedCharacters,corners,checked112⟩

def data113 : Proposal := ⟨4,113,347365524933226,346432579329130,348298470537322,0,0⟩
theorem checked113 : AcceptsUsing corners sharedCharacters (factor 0) data113 := by decide +kernel
def certificate113 : CheckedProposal 0 4 113 := ⟨data113,rfl,rfl,sharedCharacters,corners,checked113⟩

def data114 : Proposal := ⟨4,114,348420260076240,347559033257555,349281486894924,0,0⟩
theorem checked114 : AcceptsUsing corners sharedCharacters (factor 0) data114 := by decide +kernel
def certificate114 : CheckedProposal 0 4 114 := ⟨data114,rfl,rfl,sharedCharacters,corners,checked114⟩

def data115 : Proposal := ⟨4,115,349383940940805,348594160279544,350173721602066,0,0⟩
theorem checked115 : AcceptsUsing corners sharedCharacters (factor 0) data115 := by decide +kernel
def certificate115 : CheckedProposal 0 4 115 := ⟨data115,rfl,rfl,sharedCharacters,corners,checked115⟩

def data116 : Proposal := ⟨4,116,350256912703696,349538331082755,350975494324637,0,0⟩
theorem checked116 : AcceptsUsing corners sharedCharacters (factor 0) data116 := by decide +kernel
def certificate116 : CheckedProposal 0 4 116 := ⟨data116,rfl,rfl,sharedCharacters,corners,checked116⟩

def data117 : Proposal := ⟨4,117,351039487864468,350391883591005,351687092137930,0,0⟩
theorem checked117 : AcceptsUsing corners sharedCharacters (factor 0) data117 := by decide +kernel
def certificate117 : CheckedProposal 0 4 117 := ⟨data117,rfl,rfl,sharedCharacters,corners,checked117⟩

def data118 : Proposal := ⟨4,118,351731946389946,351155123108510,352308769671383,0,0⟩
theorem checked118 : AcceptsUsing corners sharedCharacters (factor 0) data118 := by decide +kernel
def certificate118 : CheckedProposal 0 4 118 := ⟨data118,rfl,rfl,sharedCharacters,corners,checked118⟩

def data119 : Proposal := ⟨4,119,352334535855489,351828322464537,352840749246441,0,0⟩
theorem checked119 : AcceptsUsing corners sharedCharacters (factor 0) data119 := by decide +kernel
def certificate119 : CheckedProposal 0 4 119 := ⟨data119,rfl,rfl,sharedCharacters,corners,checked119⟩

def data120 : Proposal := ⟨4,120,352847471578897,352411722153776,353283221004017,0,0⟩
theorem checked120 : AcceptsUsing corners sharedCharacters (factor 0) data120 := by decide +kernel
def certificate120 : CheckedProposal 0 4 120 := ⟨data120,rfl,rfl,sharedCharacters,corners,checked120⟩

def data121 : Proposal := ⟨4,121,353270936743537,352905530468487,353636343018587,0,0⟩
theorem checked121 : AcceptsUsing corners sharedCharacters (factor 0) data121 := by decide +kernel
def certificate121 : CheckedProposal 0 4 121 := ⟨data121,rfl,rfl,sharedCharacters,corners,checked121⟩

def data122 : Proposal := ⟨4,122,353605082507842,353309923619126,353900241396557,0,0⟩
theorem checked122 : AcceptsUsing corners sharedCharacters (factor 0) data122 := by decide +kernel
def certificate122 : CheckedProposal 0 4 122 := ⟨data122,rfl,rfl,sharedCharacters,corners,checked122⟩

def data123 : Proposal := ⟨4,123,353850028098874,353625045840772,354075010356977,0,0⟩
theorem checked123 : AcceptsUsing corners sharedCharacters (factor 0) data123 := by decide +kernel
def certificate123 : CheckedProposal 0 4 123 := ⟨data123,rfl,rfl,sharedCharacters,corners,checked123⟩

def data124 : Proposal := ⟨4,124,354005860888148,353851009483152,354160712293144,0,0⟩
theorem checked124 : AcceptsUsing corners sharedCharacters (factor 0) data124 := by decide +kernel
def certificate124 : CheckedProposal 0 4 124 := ⟨data124,rfl,rfl,sharedCharacters,corners,checked124⟩

def data125 : Proposal := ⟨4,125,354072636448291,353987895082565,354157377814016,0,0⟩
theorem checked125 : AcceptsUsing corners sharedCharacters (factor 0) data125 := by decide +kernel
def certificate125 : CheckedProposal 0 4 125 := ⟨data125,rfl,rfl,sharedCharacters,corners,checked125⟩

def data126 : Proposal := ⟨4,126,354050378589575,353965638117860,354135119061291,0,0⟩
theorem checked126 : AcceptsUsing corners sharedCharacters (factor 0) data126 := by decide +kernel
def certificate126 : CheckedProposal 0 4 126 := ⟨data126,rfl,rfl,sharedCharacters,corners,checked126⟩

def data127 : Proposal := ⟨4,127,353939079375684,353830973527663,354047185223705,0,0⟩
theorem checked127 : AcceptsUsing corners sharedCharacters (factor 0) data127 := by decide +kernel
def certificate127 : CheckedProposal 0 4 127 := ⟨data127,rfl,rfl,sharedCharacters,corners,checked127⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 112
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate112
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 113
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate113
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 114
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate114
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 115
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate115
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 116
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate116
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 117
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate117
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 118
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate118
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 119
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate119
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 120
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate120
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 121
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate121
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 122
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate122
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 123
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate123
                        ·
                          by_cases h : k = 0 ∧ i = 4 ∧ j = 124
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate124
                          ·
                            by_cases h : k = 0 ∧ i = 4 ∧ j = 125
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate125
                            ·
                              by_cases h : k = 0 ∧ i = 4 ∧ j = 126
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate126
                              ·
                                by_cases h : k = 0 ∧ i = 4 ∧ j = 127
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

end ABG4.R42SlopeReplayLeaves.G256R004C07
