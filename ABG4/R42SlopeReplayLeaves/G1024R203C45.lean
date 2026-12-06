module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R203C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data724 : Proposal := ⟨203,724,160831917033753,160042632758418,161621201309087,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 203 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨203,725,159771651729756,158981484617057,160561818842454,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 203 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨203,726,158714567363765,157923563178570,159505571548960,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 203 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨203,727,157660711837712,156868915649735,158452508025690,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 203 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨203,728,156610130525894,155817586668524,157402674383264,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 203 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨203,729,155562866261362,154769618292396,156356114230328,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 203 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨203,730,154518959327630,153725049992036,155312868663224,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 203 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨203,731,153478447455715,152683918650515,154272976260915,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 203 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨203,732,152441365826512,151646258567888,153236473085136,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 203 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨203,733,151407747078488,150612101471192,152203392685783,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 203 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨203,734,150377621320655,149581476529808,151173766111502,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 203 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨203,735,149351016150764,148554410376090,150147621925439,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 203 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 203 ∧ j = 724
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate724
  ·
    by_cases h : k = 2 ∧ i = 203 ∧ j = 725
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate725
    ·
      by_cases h : k = 2 ∧ i = 203 ∧ j = 726
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate726
      ·
        by_cases h : k = 2 ∧ i = 203 ∧ j = 727
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate727
        ·
          by_cases h : k = 2 ∧ i = 203 ∧ j = 728
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate728
          ·
            by_cases h : k = 2 ∧ i = 203 ∧ j = 729
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate729
            ·
              by_cases h : k = 2 ∧ i = 203 ∧ j = 730
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate730
              ·
                by_cases h : k = 2 ∧ i = 203 ∧ j = 731
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate731
                ·
                  by_cases h : k = 2 ∧ i = 203 ∧ j = 732
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate732
                  ·
                    by_cases h : k = 2 ∧ i = 203 ∧ j = 733
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate733
                    ·
                      by_cases h : k = 2 ∧ i = 203 ∧ j = 734
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate734
                      ·
                        by_cases h : k = 2 ∧ i = 203 ∧ j = 735
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate735
                        ·
                          exact none

#print axioms checked724
#print axioms checked725
#print axioms checked726
#print axioms checked727
#print axioms checked728
#print axioms checked729
#print axioms checked730
#print axioms checked731
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R203C45
