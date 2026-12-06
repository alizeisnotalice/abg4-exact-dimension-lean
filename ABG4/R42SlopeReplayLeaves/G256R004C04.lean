module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data66 : Proposal := ⟨4,66,183820559006238,179016963065993,188624154946484,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 4 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨4,67,189700012920900,184957002321531,194443023520270,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 4 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨4,68,195502711227959,190826050392363,200179372063555,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 4 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨4,69,201221911581724,196616750663441,205827072500008,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 4 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨4,70,206851638005195,202322504260261,211380771750130,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 4 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨4,71,212386675439067,207937484116620,216835866761514,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 4 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨4,72,217822544275823,213456624280053,222188464271594,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 4 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨4,73,223155460322592,218875590284531,227435330360653,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 4 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨4,74,228382285028427,224190736019877,232573834036977,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 4 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨4,75,233500470037106,229399051836394,237601888237819,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 4 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨4,76,238507999310851,234498107803917,242517890817786,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 4 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨4,77,243403331296652,239485995213026,247320667380279,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 4 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨4,78,248185342922691,244361268636260,252009417209123,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 4 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨4,79,252853276638542,249122890198318,256583663078766,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 4 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 66
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate66
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 67
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate67
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 68
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate68
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 69
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate69
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 70
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate70
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 71
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate71
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 72
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate72
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 73
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate73
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 74
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate74
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 75
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate75
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 76
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate76
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 77
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate77
                        ·
                          by_cases h : k = 0 ∧ i = 4 ∧ j = 78
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate78
                          ·
                            by_cases h : k = 0 ∧ i = 4 ∧ j = 79
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate79
                            ·
                              exact none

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

end ABG4.R42SlopeReplayLeaves.G256R004C04
