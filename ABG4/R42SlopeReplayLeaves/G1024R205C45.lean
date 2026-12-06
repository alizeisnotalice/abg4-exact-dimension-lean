module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R205C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data726 : Proposal := ⟨205,726,159618866830581,158826893217976,160410840443186,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 205 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨205,727,158574533168524,157781749270004,159367317067045,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 205 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨205,728,157533393299092,156739842667108,158326943931076,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 205 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨205,729,156495487914072,155701213362949,157289762465195,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 205 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨205,730,155460855284226,154665898854948,156255811713505,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 205 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨205,731,154429531258882,153633934185888,155225128331877,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 205 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨205,732,153401549270498,152605351950552,154197746590445,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 205 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨205,733,152376940344172,151580182307410,153173698380933,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 205 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨205,734,151355733112045,150558452995254,152153013228836,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 205 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨205,735,150337953832568,149540189354755,151135718310381,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 205 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 205 ∧ j = 726
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate726
  ·
    by_cases h : k = 2 ∧ i = 205 ∧ j = 727
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate727
    ·
      by_cases h : k = 2 ∧ i = 205 ∧ j = 728
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate728
      ·
        by_cases h : k = 2 ∧ i = 205 ∧ j = 729
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate729
        ·
          by_cases h : k = 2 ∧ i = 205 ∧ j = 730
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate730
          ·
            by_cases h : k = 2 ∧ i = 205 ∧ j = 731
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate731
            ·
              by_cases h : k = 2 ∧ i = 205 ∧ j = 732
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate732
              ·
                by_cases h : k = 2 ∧ i = 205 ∧ j = 733
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate733
                ·
                  by_cases h : k = 2 ∧ i = 205 ∧ j = 734
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate734
                  ·
                    by_cases h : k = 2 ∧ i = 205 ∧ j = 735
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate735
                    ·
                      exact none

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

end ABG4.R42SlopeReplayLeaves.G1024R205C45
