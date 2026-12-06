module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data65 : Proposal := ⟨6,65,184224256300365,179383523130622,189064989470107,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 6 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨6,66,190100003084258,185320429744507,194879576424008,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 6 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨6,67,195898765478143,191186163237062,200611367719224,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 6 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨6,68,201613785437035,196973338366410,206254232507659,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 6 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨6,69,207239085583348,202675343469008,211802827697687,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 6 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨6,70,212769460497956,208286351377394,217252569618518,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 6 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨6,71,218200448319121,213801305765512,222599590872729,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 6 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨6,72,223528288173154,219215888877645,227840687468664,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 6 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨6,73,228749868298445,224526476133953,232973260462938,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 6 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨6,74,233862668911760,229730082367118,237995255456403,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 6 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨6,75,238864703026209,234824303592720,242905102459698,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 6 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨6,76,243754457643939,239807257364727,247701657923150,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 6 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨6,77,248530837058072,244677523987738,252384150128405,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 6 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨6,78,253193109425691,249434090185950,256952128665432,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 6 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨6,79,257740857317615,254076296277842,261405418357389,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 6 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 65
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate65
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 66
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate66
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 67
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate67
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 68
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate68
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 69
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate69
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 70
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate70
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 71
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate71
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 72
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate72
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 73
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate73
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 74
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate74
                    ·
                      by_cases h : k = 0 ∧ i = 6 ∧ j = 75
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate75
                      ·
                        by_cases h : k = 0 ∧ i = 6 ∧ j = 76
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate76
                        ·
                          by_cases h : k = 0 ∧ i = 6 ∧ j = 77
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate77
                          ·
                            by_cases h : k = 0 ∧ i = 6 ∧ j = 78
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate78
                            ·
                              by_cases h : k = 0 ∧ i = 6 ∧ j = 79
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate79
                              ·
                                exact none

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

end ABG4.R42SlopeReplayLeaves.G256R006C04
