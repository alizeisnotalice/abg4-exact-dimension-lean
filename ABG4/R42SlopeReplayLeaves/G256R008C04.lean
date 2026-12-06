module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data64 : Proposal := ⟨8,64,184783264565438,179904984721936,189661544408940,0,0⟩
theorem checked64 : AcceptsUsing corners sharedCharacters (factor 0) data64 := by decide +kernel
def certificate64 : CheckedProposal 0 8 64 := ⟨data64,rfl,rfl,sharedCharacters,corners,checked64⟩

def data65 : Proposal := ⟨8,65,190653449241147,185837081309250,195469817173043,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 8 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨8,66,196446341291216,191697744217991,201194938364442,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 8 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨8,67,202155166627623,197479554197666,206830779057581,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 8 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨8,68,207773950296554,203175886806088,212372013787019,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 8 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨8,69,213297503379043,208780918911757,217814087846329,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 8 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨8,70,218721390675011,214289610940278,223153170409744,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 8 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨8,71,224041884788913,219697670981195,228386098596631,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 8 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨8,72,229255911501804,225001506322629,233510316680979,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 8 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨8,73,234360990453069,230198167178929,238523813727209,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 8 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨8,74,239355174285901,235285286482246,243425062089556,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 8 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨8,75,244236988609640,240261018732810,248212958486470,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 8 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨8,76,249005374439453,245123980111488,252886768767418,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 8 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨8,77,253659634204052,249873191384434,257446077023671,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 8 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨8,78,258199381962944,254508024582447,261890739343441,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 8 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨8,79,262624498134277,259028154011040,266220842257515,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 8 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 64
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate64
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 65
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate65
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 66
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate66
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 67
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate67
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 68
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate68
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 69
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate69
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 70
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate70
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 71
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate71
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 72
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate72
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 73
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate73
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 74
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate74
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 75
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate75
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 76
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate76
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 77
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate77
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 78
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate78
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 79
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

end ABG4.R42SlopeReplayLeaves.G256R008C04
