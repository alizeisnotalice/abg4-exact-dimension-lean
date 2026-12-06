module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data68 : Proposal := ⟨0,68,183458212041503,178728773363683,188187650719322,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 0 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨0,69,189340763403716,184671158940418,194010367867013,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 0 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨0,70,195146768590448,190542685672377,199750851508519,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 0 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨0,71,200869502475393,196336024092460,205402980858325,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 0 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨0,72,206502992757093,202044589294889,210961396219298,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 0 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨0,73,212042017491793,207662557484813,216421477498774,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 0 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨0,74,217482082338295,213184857653869,221779307022720,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 0 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨0,75,222819382877507,218607144098144,227031621656870,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 0 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨0,76,228050756812079,223925755146580,232175758477578,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 0 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨0,77,233173630113151,229137662817023,237209597409280,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 0 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨0,78,238185960388853,234240417325997,242131503451708,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 0 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨0,79,243086179988225,239232089564660,246940270411791,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 0 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 68
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate68
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 69
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate69
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 70
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate70
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 71
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate71
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 72
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate72
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 73
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate73
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 74
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate74
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 75
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate75
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 76
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate76
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 77
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate77
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 78
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate78
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 79
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate79
                        ·
                          exact none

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

end ABG4.R42SlopeReplayLeaves.G256R000C04
