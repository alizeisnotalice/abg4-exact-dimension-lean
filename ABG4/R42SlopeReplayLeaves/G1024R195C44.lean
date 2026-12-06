module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R195C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data716 : Proposal := ⟨195,716,166450570747807,165675084246933,167226057248680,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 195 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨195,717,165325545844980,164548823246632,166102268443327,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 195 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨195,718,164203410927154,163425505842916,164981316011393,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 195 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨195,719,163084247010894,162305212696807,163863281324981,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 195 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 195 ∧ j = 716
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate716
  ·
    by_cases h : k = 2 ∧ i = 195 ∧ j = 717
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate717
    ·
      by_cases h : k = 2 ∧ i = 195 ∧ j = 718
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate718
      ·
        by_cases h : k = 2 ∧ i = 195 ∧ j = 719
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate719
        ·
          exact none

#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R195C44
