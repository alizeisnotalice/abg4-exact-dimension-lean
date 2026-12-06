module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C07

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data112 : Proposal := ⟨10,112,350221780143706,349378138996821,351065421290590,0,0⟩
theorem checked112 : AcceptsUsing corners sharedCharacters (factor 0) data112 := by decide +kernel
def certificate112 : CheckedProposal 0 10 112 := ⟨data112,rfl,rfl,sharedCharacters,corners,checked112⟩

def data113 : Proposal := ⟨10,113,351089609255805,350317116419679,351862102091931,0,0⟩
theorem checked113 : AcceptsUsing corners sharedCharacters (factor 0) data113 := by decide +kernel
def certificate113 : CheckedProposal 0 10 113 := ⟨data113,rfl,rfl,sharedCharacters,corners,checked113⟩

def data114 : Proposal := ⟨10,114,351867579014982,351165976321843,352569181708121,0,0⟩
theorem checked114 : AcceptsUsing corners sharedCharacters (factor 0) data114 := by decide +kernel
def certificate114 : CheckedProposal 0 10 114 := ⟨data114,rfl,rfl,sharedCharacters,corners,checked114⟩

def data115 : Proposal := ⟨10,115,352555966260231,351925020869604,353186911650858,0,0⟩
theorem checked115 : AcceptsUsing corners sharedCharacters (factor 0) data115 := by decide +kernel
def certificate115 : CheckedProposal 0 10 115 := ⟨data115,rfl,rfl,sharedCharacters,corners,checked115⟩

def data116 : Proposal := ⟨10,116,353155015767169,352594520042568,353715511491770,0,0⟩
theorem checked116 : AcceptsUsing corners sharedCharacters (factor 0) data116 := by decide +kernel
def certificate116 : CheckedProposal 0 10 116 := ⟨data116,rfl,rfl,sharedCharacters,corners,checked116⟩

def data117 : Proposal := ⟨10,117,353664940393396,353174711786627,354155169000166,0,0⟩
theorem checked117 : AcceptsUsing corners sharedCharacters (factor 0) data117 := by decide +kernel
def certificate117 : CheckedProposal 0 10 117 := ⟨data117,rfl,rfl,sharedCharacters,corners,checked117⟩

def data118 : Proposal := ⟨10,118,354085921211083,353665802156620,354506040265546,0,0⟩
theorem checked118 : AcceptsUsing corners sharedCharacters (factor 0) data118 := by decide +kernel
def certificate118 : CheckedProposal 0 10 118 := ⟨data118,rfl,rfl,sharedCharacters,corners,checked118⟩

def data119 : Proposal := ⟨10,119,354418107624175,354067965445650,354768249802700,0,0⟩
theorem checked119 : AcceptsUsing corners sharedCharacters (factor 0) data119 := by decide +kernel
def certificate119 : CheckedProposal 0 10 119 := ⟨data119,rfl,rfl,sharedCharacters,corners,checked119⟩

def data120 : Proposal := ⟨10,120,354661617468080,354381344298552,354941890637608,0,0⟩
theorem checked120 : AcceptsUsing corners sharedCharacters (factor 0) data120 := by decide +kernel
def certificate120 : CheckedProposal 0 10 120 := ⟨data120,rfl,rfl,sharedCharacters,corners,checked120⟩

def data121 : Proposal := ⟨10,121,354816537090160,354606049807476,355027024372843,0,0⟩
theorem checked121 : AcceptsUsing corners sharedCharacters (factor 0) data121 := by decide +kernel
def certificate121 : CheckedProposal 0 10 121 := ⟨data121,rfl,rfl,sharedCharacters,corners,checked121⟩

def data122 : Proposal := ⟨10,122,354882921409746,354742161588033,355023681231460,0,0⟩
theorem checked122 : AcceptsUsing corners sharedCharacters (factor 0) data122 := by decide +kernel
def certificate122 : CheckedProposal 0 10 122 := ⟨data122,rfl,rfl,sharedCharacters,corners,checked122⟩

def data123 : Proposal := ⟨10,123,354860793956759,354720025328537,355001562584981,0,0⟩
theorem checked123 : AcceptsUsing corners sharedCharacters (factor 0) data123 := by decide +kernel
def certificate123 : CheckedProposal 0 10 123 := ⟨data123,rfl,rfl,sharedCharacters,corners,checked123⟩

def data124 : Proposal := ⟨10,124,354750146888354,354586102154403,354914191622305,0,0⟩
theorem checked124 : AcceptsUsing corners sharedCharacters (factor 0) data124 := by decide +kernel
def certificate124 : CheckedProposal 0 10 124 := ⟨data124,rfl,rfl,sharedCharacters,corners,checked124⟩

def data125 : Proposal := ⟨10,125,354550940983370,354363578022551,354738303944190,0,0⟩
theorem checked125 : AcceptsUsing corners sharedCharacters (factor 0) data125 := by decide +kernel
def certificate125 : CheckedProposal 0 10 125 := ⟨data125,rfl,rfl,sharedCharacters,corners,checked125⟩

def data126 : Proposal := ⟨10,126,354263105614644,354052373981467,354473837247820,0,0⟩
theorem checked126 : AcceptsUsing corners sharedCharacters (factor 0) data126 := by decide +kernel
def certificate126 : CheckedProposal 0 10 126 := ⟨data126,rfl,rfl,sharedCharacters,corners,checked126⟩

def data127 : Proposal := ⟨10,127,353886538699595,353630685833775,354142391565415,0,0⟩
theorem checked127 : AcceptsUsing corners sharedCharacters (factor 0) data127 := by decide +kernel
def certificate127 : CheckedProposal 0 10 127 := ⟨data127,rfl,rfl,sharedCharacters,corners,checked127⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 112
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate112
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 113
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate113
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 114
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate114
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 115
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate115
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 116
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate116
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 117
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate117
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 118
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate118
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 119
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate119
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 120
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate120
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 121
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate121
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 122
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate122
                      ·
                        by_cases h : k = 0 ∧ i = 10 ∧ j = 123
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate123
                        ·
                          by_cases h : k = 0 ∧ i = 10 ∧ j = 124
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate124
                          ·
                            by_cases h : k = 0 ∧ i = 10 ∧ j = 125
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate125
                            ·
                              by_cases h : k = 0 ∧ i = 10 ∧ j = 126
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate126
                              ·
                                by_cases h : k = 0 ∧ i = 10 ∧ j = 127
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

end ABG4.R42SlopeReplayLeaves.G256R010C07
