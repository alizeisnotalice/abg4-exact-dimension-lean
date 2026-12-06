module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R207C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data728 : Proposal := ⟨207,728,158479103191654,157684705011088,159273501372221,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 207 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨207,729,157450464226403,156655321900556,158245606552250,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 207 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨207,730,156425012287445,155629167143940,157220857430950,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 207 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨207,731,155402781448928,154606274049820,156199288848036,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 207 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨207,732,154383803498596,153586673610964,155180933386229,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 207 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨207,733,153368107948899,152570394517469,154165821380330,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 207 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨207,734,152355722052653,151557463174513,153153980930793,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 207 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨207,735,151346670823189,150547903724664,152145437921715,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 207 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 207 ∧ j = 728
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate728
  ·
    by_cases h : k = 2 ∧ i = 207 ∧ j = 729
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate729
    ·
      by_cases h : k = 2 ∧ i = 207 ∧ j = 730
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate730
      ·
        by_cases h : k = 2 ∧ i = 207 ∧ j = 731
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate731
        ·
          by_cases h : k = 2 ∧ i = 207 ∧ j = 732
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate732
          ·
            by_cases h : k = 2 ∧ i = 207 ∧ j = 733
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate733
            ·
              by_cases h : k = 2 ∧ i = 207 ∧ j = 734
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate734
              ·
                by_cases h : k = 2 ∧ i = 207 ∧ j = 735
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate735
                ·
                  exact none

#print axioms checked728
#print axioms checked729
#print axioms checked730
#print axioms checked731
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R207C45
