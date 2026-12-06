module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R191C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data714 : Proposal := ⟨191,714,167425443583344,166656101178882,168194785987807,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 191 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨191,715,166273835990872,165503159807901,167044512173842,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 191 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨191,716,165125000667862,164353046717876,165896954617849,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 191 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨191,717,163979031381343,163205855444449,164752207318238,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 191 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨191,718,162836019403493,162061676958114,163610361848872,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 191 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨191,719,161696053406698,160920599559643,162471507253753,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 191 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 191 ∧ j = 714
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate714
  ·
    by_cases h : k = 2 ∧ i = 191 ∧ j = 715
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate715
    ·
      by_cases h : k = 2 ∧ i = 191 ∧ j = 716
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate716
      ·
        by_cases h : k = 2 ∧ i = 191 ∧ j = 717
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate717
        ·
          by_cases h : k = 2 ∧ i = 191 ∧ j = 718
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate718
          ·
            by_cases h : k = 2 ∧ i = 191 ∧ j = 719
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate719
            ·
              exact none

#print axioms checked714
#print axioms checked715
#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R191C44
