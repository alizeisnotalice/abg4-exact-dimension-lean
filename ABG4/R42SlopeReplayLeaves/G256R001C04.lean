module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data67 : Proposal := ⟨1,67,180526709867412,175750951799098,185302467935726,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 1 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨1,68,186444493932289,181725649256415,191163338608162,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 1 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨1,69,192289351089711,187633415484460,196945286694962,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 1 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨1,70,198054184088710,193466561418689,202641806758732,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 1 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨1,71,203732641915133,199218124135268,208247159694998,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 1 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨1,72,209319129256129,204881897819271,213756360692988,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 1 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨1,73,214808792907860,210452437012800,219165148802920,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 1 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨1,74,220197490660109,215925037869457,224469943450760,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 1 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨1,75,225481747779809,221295703014285,229667792545333,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 1 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨1,76,230658705544669,226561095082446,234756316006893,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 1 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨1,77,235726065496504,231718483268953,239733647724054,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 1 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨1,78,240682032297072,236765686405698,244598378188446,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 1 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨1,79,245525257343856,241701015286750,249349499400961,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 1 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 67
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate67
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 68
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate68
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 69
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate69
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 70
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate70
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 71
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate71
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 72
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate72
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 73
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate73
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 74
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate74
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 75
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate75
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 76
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate76
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 77
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate77
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 78
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate78
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 79
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate79
                          ·
                            exact none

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

end ABG4.R42SlopeReplayLeaves.G256R001C04
