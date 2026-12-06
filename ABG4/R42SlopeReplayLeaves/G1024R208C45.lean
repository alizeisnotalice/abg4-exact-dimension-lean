module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R208C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data730 : Proposal := ⟨208,730,156915191072709,156118960302354,157711421843063,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 208 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨208,731,155897471251720,155100567263798,156694375239642,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 208 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨208,732,154882959466516,154085421709521,155680497223512,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 208 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨208,733,153871684509678,153073551631662,154669817387695,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 208 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨208,734,152863672979562,152064982803552,153662363155571,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 208 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨208,735,151858949300832,151059738802338,152658159799327,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 208 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 208 ∧ j = 730
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate730
  ·
    by_cases h : k = 2 ∧ i = 208 ∧ j = 731
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate731
    ·
      by_cases h : k = 2 ∧ i = 208 ∧ j = 732
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate732
      ·
        by_cases h : k = 2 ∧ i = 208 ∧ j = 733
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate733
        ·
          by_cases h : k = 2 ∧ i = 208 ∧ j = 734
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate734
          ·
            by_cases h : k = 2 ∧ i = 208 ∧ j = 735
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate735
            ·
              exact none

#print axioms checked730
#print axioms checked731
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R208C45
