module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data64 : Proposal := ⟨13,64,201376986841764,196575688876411,206178284807118,0,0⟩
theorem checked64 : AcceptsUsing corners sharedCharacters (factor 0) data64 := by decide +kernel
def certificate64 : CheckedProposal 0 13 64 := ⟨data64,rfl,rfl,sharedCharacters,corners,checked64⟩

def data65 : Proposal := ⟨13,65,207013421631250,202290424008353,211736419254146,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 13 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨13,66,212556133815578,207915632857969,217196634773187,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 13 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨13,67,218000422622954,213445960506341,222554884739567,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 13 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨13,68,223342342161295,218876851682253,227807832640337,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 13 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨13,69,228578640628192,224204496425023,232952784831361,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 13 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨13,70,233706695063190,229425767848833,237987622277548,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 13 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨13,71,238724445004992,234538156193800,242910733816185,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 13 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨13,72,243630327521370,239539702358232,247720952684508,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 13 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨13,73,248423215317594,244428933225285,252417497409903,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 13 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨13,74,253102359011479,249204800357374,256999917665583,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 13 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨13,75,257667334183310,253866623038796,261468045327823,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 13 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨13,76,262117993451028,258414036191353,265821950710704,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 13 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨13,77,266454423565242,262846943351417,270061903779066,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 13 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨13,78,270676907344627,267165474659045,274188340030210,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 13 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨13,79,274785890161636,271369949650221,278201830673050,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 13 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 64
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate64
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 65
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate65
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 66
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate66
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 67
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate67
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 68
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate68
          ·
            by_cases h : k = 0 ∧ i = 13 ∧ j = 69
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate69
            ·
              by_cases h : k = 0 ∧ i = 13 ∧ j = 70
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate70
              ·
                by_cases h : k = 0 ∧ i = 13 ∧ j = 71
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate71
                ·
                  by_cases h : k = 0 ∧ i = 13 ∧ j = 72
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate72
                  ·
                    by_cases h : k = 0 ∧ i = 13 ∧ j = 73
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate73
                    ·
                      by_cases h : k = 0 ∧ i = 13 ∧ j = 74
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate74
                      ·
                        by_cases h : k = 0 ∧ i = 13 ∧ j = 75
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate75
                        ·
                          by_cases h : k = 0 ∧ i = 13 ∧ j = 76
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate76
                          ·
                            by_cases h : k = 0 ∧ i = 13 ∧ j = 77
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate77
                            ·
                              by_cases h : k = 0 ∧ i = 13 ∧ j = 78
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate78
                              ·
                                by_cases h : k = 0 ∧ i = 13 ∧ j = 79
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate79
                                ·
                                  exact none

#print axioms checked64
#print axioms checked65
#print axioms checked66
#print axioms checked67
#print axioms checked68
#print axioms checked69
#print axioms checked70
#print axioms checked71
#print axioms checked72
#print axioms checked73
#print axioms checked74
#print axioms checked75
#print axioms checked76
#print axioms checked77
#print axioms checked78
#print axioms checked79

end ABG4.R42SlopeReplayLeaves.G256R013C04
