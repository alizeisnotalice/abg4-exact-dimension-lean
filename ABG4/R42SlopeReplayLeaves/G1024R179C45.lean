module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R179C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data720 : Proposal := ⟨179,720,157038896747885,156277252437539,157800541058231,0,0⟩
theorem checked720 : AcceptsUsing corners sharedCharacters (factor 2) data720 := by decide +kernel
def certificate720 : CheckedProposal 2 179 720 := ⟨data720,rfl,rfl,sharedCharacters,corners,checked720⟩

def data721 : Proposal := ⟨179,721,155842546770264,155079952878508,156605140662019,0,0⟩
theorem checked721 : AcceptsUsing corners sharedCharacters (factor 2) data721 := by decide +kernel
def certificate721 : CheckedProposal 2 179 721 := ⟨data721,rfl,rfl,sharedCharacters,corners,checked721⟩

def data722 : Proposal := ⟨179,722,154649674999934,153886189883834,155413160116034,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 179 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨179,723,153460382378479,152696063659992,154224701096967,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 179 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨179,724,152274766300689,151509670783335,153039861818043,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 179 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨179,725,151092920495081,150327104082620,151858736907543,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 179 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨179,726,149914934913220,149148452530650,150681417295790,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 179 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨179,727,148740895628295,147973801145521,149507990111069,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 179 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨179,728,147570884743394,146803230901844,148338538584943,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 179 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨179,729,146404980309848,145636818652345,147173141967352,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 179 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨179,730,145243256255988,144474637060145,146011875451832,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 179 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨179,731,144085782326581,143316754541992,144854810111170,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 179 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨179,732,142932624033194,142163235222650,143702012843738,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 179 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨179,733,141783842615637,141014138900595,142553546330679,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 179 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 179 ∧ j = 720
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate720
  ·
    by_cases h : k = 2 ∧ i = 179 ∧ j = 721
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate721
    ·
      by_cases h : k = 2 ∧ i = 179 ∧ j = 722
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate722
      ·
        by_cases h : k = 2 ∧ i = 179 ∧ j = 723
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate723
        ·
          by_cases h : k = 2 ∧ i = 179 ∧ j = 724
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate724
          ·
            by_cases h : k = 2 ∧ i = 179 ∧ j = 725
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate725
            ·
              by_cases h : k = 2 ∧ i = 179 ∧ j = 726
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate726
              ·
                by_cases h : k = 2 ∧ i = 179 ∧ j = 727
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate727
                ·
                  by_cases h : k = 2 ∧ i = 179 ∧ j = 728
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate728
                  ·
                    by_cases h : k = 2 ∧ i = 179 ∧ j = 729
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate729
                    ·
                      by_cases h : k = 2 ∧ i = 179 ∧ j = 730
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate730
                      ·
                        by_cases h : k = 2 ∧ i = 179 ∧ j = 731
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate731
                        ·
                          by_cases h : k = 2 ∧ i = 179 ∧ j = 732
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate732
                          ·
                            by_cases h : k = 2 ∧ i = 179 ∧ j = 733
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate733
                            ·
                              exact none

#print axioms checked720
#print axioms checked721
#print axioms checked722
#print axioms checked723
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

end ABG4.R42SlopeReplayLeaves.G1024R179C45
