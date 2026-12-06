module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R003C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data66 : Proposal := ⟨3,66,180708279914887,175895328574249,185521231255526,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 3 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨3,67,186624581263672,181868893489198,191380269038146,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 3 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨3,68,192467858350108,187775470890374,197160245809843,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 3 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨3,69,198231001113249,193607354171493,202854648055005,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 3 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨3,70,203907653315355,199357570101451,208457736529258,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 3 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨3,71,209492220470774,205019908555762,213964532385786,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 3 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨3,72,214979854820812,210588924542356,219370785099267,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 3 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨3,73,220366422944744,216059918320031,224672927569456,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 3 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨3,74,225648461156394,221428899252095,229868023060694,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 3 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨3,75,230823123143102,226692538488828,234953707797375,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 3 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨3,76,235888123507470,231848114814336,239928132200603,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 3 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨3,77,240841680076521,236893457165757,244789902987285,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 3 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨3,78,245682457113163,241826886530813,249538027695512,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 3 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨3,79,250409510935287,246647159209504,254171862661071,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 3 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 3 ∧ j = 66
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate66
  ·
    by_cases h : k = 0 ∧ i = 3 ∧ j = 67
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate67
    ·
      by_cases h : k = 0 ∧ i = 3 ∧ j = 68
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate68
      ·
        by_cases h : k = 0 ∧ i = 3 ∧ j = 69
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate69
        ·
          by_cases h : k = 0 ∧ i = 3 ∧ j = 70
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate70
          ·
            by_cases h : k = 0 ∧ i = 3 ∧ j = 71
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate71
            ·
              by_cases h : k = 0 ∧ i = 3 ∧ j = 72
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate72
              ·
                by_cases h : k = 0 ∧ i = 3 ∧ j = 73
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate73
                ·
                  by_cases h : k = 0 ∧ i = 3 ∧ j = 74
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate74
                  ·
                    by_cases h : k = 0 ∧ i = 3 ∧ j = 75
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate75
                    ·
                      by_cases h : k = 0 ∧ i = 3 ∧ j = 76
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate76
                      ·
                        by_cases h : k = 0 ∧ i = 3 ∧ j = 77
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate77
                        ·
                          by_cases h : k = 0 ∧ i = 3 ∧ j = 78
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate78
                          ·
                            by_cases h : k = 0 ∧ i = 3 ∧ j = 79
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

end ABG4.R42SlopeReplayLeaves.G256R003C04
