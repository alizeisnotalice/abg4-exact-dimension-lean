module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data64 : Proposal := ⟨10,64,191367474809109,186514018238027,196220931380191,0,0⟩
theorem checked64 : AcceptsUsing corners sharedCharacters (factor 0) data64 := by decide +kernel
def certificate64 : CheckedProposal 0 10 64 := ⟨data64,rfl,rfl,sharedCharacters,corners,checked64⟩

def data65 : Proposal := ⟨10,65,197152099647156,192367418333073,201936780961239,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 10 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨10,66,202852263992067,198141592529672,207562935454462,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 10 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨10,67,208462002859359,203829907932539,213094097786179,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 10 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨10,68,213976153497202,209426552979572,218525754014832,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 10 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨10,69,219390318273826,214926514521032,223854122026621,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 10 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨10,70,224700814717016,220325537420507,229076092013524,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 10 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨10,71,229904617600193,225620072317472,234189162882915,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 10 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨10,72,234999297051649,230807216312513,239191377790784,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 10 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨10,73,239982955761633,235884650392475,244081261130792,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 10 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨10,74,244854167546523,240850576509272,248857758583775,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 10 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨10,75,249611918834556,245703656423901,253520181245211,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 10 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨10,76,254255554073666,250442953753459,258068154393874,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 10 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨10,77,258784725622804,255067880118481,262501571127126,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 10 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨10,78,263199348359568,259578145871696,266820550847439,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 10 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨10,79,267499559001214,263973715581059,271025402421369,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 10 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 64
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate64
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 65
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate65
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 66
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate66
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 67
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate67
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 68
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate68
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 69
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate69
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 70
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate70
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 71
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate71
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 72
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate72
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 73
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate73
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 74
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate74
                      ·
                        by_cases h : k = 0 ∧ i = 10 ∧ j = 75
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate75
                        ·
                          by_cases h : k = 0 ∧ i = 10 ∧ j = 76
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate76
                          ·
                            by_cases h : k = 0 ∧ i = 10 ∧ j = 77
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate77
                            ·
                              by_cases h : k = 0 ∧ i = 10 ∧ j = 78
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate78
                              ·
                                by_cases h : k = 0 ∧ i = 10 ∧ j = 79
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

end ABG4.R42SlopeReplayLeaves.G256R010C04
