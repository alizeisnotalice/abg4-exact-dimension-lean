module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨4,48,74486102625025,69663943434334,79308261815716,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 4 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨4,49,80362013472411,75506005480939,85218021463883,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 4 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def data50 : Proposal := ⟨4,50,86289685159630,81403346804683,91176023514576,0,0⟩
theorem checked50 : AcceptsUsing corners sharedCharacters (factor 0) data50 := by decide +kernel
def certificate50 : CheckedProposal 0 4 50 := ⟨data50,rfl,rfl,sharedCharacters,corners,checked50⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 50
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate50
      ·
        exact none

#print axioms checked48
#print axioms checked49
#print axioms checked50

end ABG4.R42SlopeReplayLeaves.G256R004C03
