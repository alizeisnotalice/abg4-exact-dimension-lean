module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data67 : Proposal := ⟨2,67,183566447771271,178799823909047,188333071633495,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 2 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨2,68,189448097143834,184741628182062,194154566105606,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 2 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨2,69,195253137395016,190612545616598,199893729173434,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 2 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨2,70,200974837935225,196405238976385,205544436894066,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 2 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨2,71,206607225116798,202113118968834,211101331264763,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 2 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨2,72,212145078869798,207730360189437,216559797550160,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 2 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨2,73,217583909129647,213251892209837,221915926049458,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 2 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨2,74,222919917444375,218673371557191,227166463331559,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 2 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨2,75,228149948576637,223991139970792,232308757182481,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 2 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨2,76,233271436166274,229202173660501,237340698672047,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 2 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨2,77,238282345719633,234304027492881,242260663946385,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 2 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨2,78,243181117426963,239294777212370,247067457641556,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 2 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨2,79,247966610628421,244172962041668,251760259215175,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 2 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 67
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate67
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 68
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate68
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 69
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate69
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 70
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate70
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 71
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate71
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 72
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate72
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 73
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate73
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 74
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate74
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 75
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate75
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 76
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate76
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 77
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate77
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 78
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate78
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 79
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

end ABG4.R42SlopeReplayLeaves.G256R002C04
