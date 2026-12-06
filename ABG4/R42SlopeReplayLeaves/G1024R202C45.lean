module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R202C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data724 : Proposal := ⟨202,724,160398202792715,159609447139738,161186958445691,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 202 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨202,725,159333067733715,158543437401469,160122698065962,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 202 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨202,726,158271150810611,157480691985169,159061609636054,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 202 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨202,727,157212501163908,156421259319636,158003743008180,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 202 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨202,728,156157165344759,155365185201994,156949145487524,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 202 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨202,729,155105187299605,154312512784291,155897861814920,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 202 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨202,730,154056608360321,153263282565721,154849934154921,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 202 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨202,731,153011467239873,152217532390491,153805402089255,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 202 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨202,732,151969800033516,151175297451286,152764302615746,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 202 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨202,733,150931640225492,150136610298358,151726670152626,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 202 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨202,734,149897018701205,149101500854157,150692536548254,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 202 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨202,735,148865963764816,148069996433447,149661931096185,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 202 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 202 ∧ j = 724
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate724
  ·
    by_cases h : k = 2 ∧ i = 202 ∧ j = 725
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate725
    ·
      by_cases h : k = 2 ∧ i = 202 ∧ j = 726
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate726
      ·
        by_cases h : k = 2 ∧ i = 202 ∧ j = 727
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate727
        ·
          by_cases h : k = 2 ∧ i = 202 ∧ j = 728
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate728
          ·
            by_cases h : k = 2 ∧ i = 202 ∧ j = 729
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate729
            ·
              by_cases h : k = 2 ∧ i = 202 ∧ j = 730
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate730
              ·
                by_cases h : k = 2 ∧ i = 202 ∧ j = 731
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate731
                ·
                  by_cases h : k = 2 ∧ i = 202 ∧ j = 732
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate732
                  ·
                    by_cases h : k = 2 ∧ i = 202 ∧ j = 733
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate733
                    ·
                      by_cases h : k = 2 ∧ i = 202 ∧ j = 734
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate734
                      ·
                        by_cases h : k = 2 ∧ i = 202 ∧ j = 735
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

end ABG4.R42SlopeReplayLeaves.G1024R202C45
