module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R200C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data722 : Proposal := ⟨200,722,161708389660766,160922675457877,162494103863655,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 200 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨200,723,160627036815014,159840367846564,161413705783463,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 200 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨200,724,159548863508661,158761288143425,160336438873898,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 200 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨200,725,158473926795681,157685492752731,159262360838632,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 200 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨200,726,157402281071916,156613035372188,158191526771643,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 200 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨200,727,156333978044432,155543966964093,157123989124770,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 200 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨200,728,155269066706617,154478335732373,156059797680861,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 200 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨200,729,154207593319096,153416187105573,154998999532618,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 200 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨200,730,153149601396509,152357563725853,153941639067165,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 200 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨200,731,152095131700221,151302505444001,152887757956440,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 200 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨200,732,151044222236934,150251049320495,151837395153373,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 200 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨200,733,149996908263227,149203229632549,150790586893906,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 200 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨200,734,148953222295968,148159077887147,149747366704789,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 200 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨200,735,147913194128551,147118622839975,148707765417127,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 200 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 200 ∧ j = 722
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate722
  ·
    by_cases h : k = 2 ∧ i = 200 ∧ j = 723
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate723
    ·
      by_cases h : k = 2 ∧ i = 200 ∧ j = 724
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate724
      ·
        by_cases h : k = 2 ∧ i = 200 ∧ j = 725
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate725
        ·
          by_cases h : k = 2 ∧ i = 200 ∧ j = 726
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate726
          ·
            by_cases h : k = 2 ∧ i = 200 ∧ j = 727
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate727
            ·
              by_cases h : k = 2 ∧ i = 200 ∧ j = 728
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate728
              ·
                by_cases h : k = 2 ∧ i = 200 ∧ j = 729
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate729
                ·
                  by_cases h : k = 2 ∧ i = 200 ∧ j = 730
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate730
                  ·
                    by_cases h : k = 2 ∧ i = 200 ∧ j = 731
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate731
                    ·
                      by_cases h : k = 2 ∧ i = 200 ∧ j = 732
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate732
                      ·
                        by_cases h : k = 2 ∧ i = 200 ∧ j = 733
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate733
                        ·
                          by_cases h : k = 2 ∧ i = 200 ∧ j = 734
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate734
                          ·
                            by_cases h : k = 2 ∧ i = 200 ∧ j = 735
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate735
                            ·
                              exact none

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
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R200C45
