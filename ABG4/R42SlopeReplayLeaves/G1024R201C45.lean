module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R201C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data722 : Proposal := ⟨201,722,162120086360490,161333776023181,162906396697798,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 201 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨201,723,161043712766056,160256440592549,161830984939563,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 201 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨201,724,159970485328011,159182299241670,160758671414351,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 201 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨201,725,158900459683912,158111406972396,159689512395428,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 201 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨201,726,157833688871123,157043816139238,158623561603007,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 201 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨201,727,156770223298437,155979576422738,157560870174136,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 201 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨201,728,155710110723266,154918734808562,156501486637969,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 201 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨201,729,154653396234453,153861335572323,155445456896583,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 201 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨201,730,153600122240781,152807420270239,154392824211323,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 201 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨201,731,152550328465183,151757027735596,153343629194769,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 201 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨201,732,151504051944688,150710194081057,152297909808319,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 201 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨201,733,150461327036070,149666952706756,151255701365384,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 201 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨201,734,149422185427166,148627334314151,150217036540181,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 201 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨201,735,148386656153826,147591366925589,149181945382062,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 201 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 201 ∧ j = 722
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate722
  ·
    by_cases h : k = 2 ∧ i = 201 ∧ j = 723
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate723
    ·
      by_cases h : k = 2 ∧ i = 201 ∧ j = 724
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate724
      ·
        by_cases h : k = 2 ∧ i = 201 ∧ j = 725
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate725
        ·
          by_cases h : k = 2 ∧ i = 201 ∧ j = 726
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate726
          ·
            by_cases h : k = 2 ∧ i = 201 ∧ j = 727
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate727
            ·
              by_cases h : k = 2 ∧ i = 201 ∧ j = 728
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate728
              ·
                by_cases h : k = 2 ∧ i = 201 ∧ j = 729
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate729
                ·
                  by_cases h : k = 2 ∧ i = 201 ∧ j = 730
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate730
                  ·
                    by_cases h : k = 2 ∧ i = 201 ∧ j = 731
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate731
                    ·
                      by_cases h : k = 2 ∧ i = 201 ∧ j = 732
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate732
                      ·
                        by_cases h : k = 2 ∧ i = 201 ∧ j = 733
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate733
                        ·
                          by_cases h : k = 2 ∧ i = 201 ∧ j = 734
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate734
                          ·
                            by_cases h : k = 2 ∧ i = 201 ∧ j = 735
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

end ABG4.R42SlopeReplayLeaves.G1024R201C45
