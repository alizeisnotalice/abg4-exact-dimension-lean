module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data48 : Proposal := ⟨0,48,62375645115964,57736714955938,67014575275989,0,0⟩
theorem checked48 : AcceptsUsing corners sharedCharacters (factor 0) data48 := by decide +kernel
def certificate48 : CheckedProposal 0 0 48 := ⟨data48,rfl,rfl,sharedCharacters,corners,checked48⟩

def data49 : Proposal := ⟨0,49,68143835948360,63453364734951,72834307161769,0,0⟩
theorem checked49 : AcceptsUsing corners sharedCharacters (factor 0) data49 := by decide +kernel
def certificate49 : CheckedProposal 0 0 49 := ⟨data49,rfl,rfl,sharedCharacters,corners,checked49⟩

def data50 : Proposal := ⟨0,50,73980309372088,69247008487180,78713610256995,0,0⟩
theorem checked50 : AcceptsUsing corners sharedCharacters (factor 0) data50 := by decide +kernel
def certificate50 : CheckedProposal 0 0 50 := ⟨data50,rfl,rfl,sharedCharacters,corners,checked50⟩

def data51 : Proposal := ⟨0,51,79874703537387,75104544822033,84644862252740,0,0⟩
theorem checked51 : AcceptsUsing corners sharedCharacters (factor 0) data51 := by decide +kernel
def certificate51 : CheckedProposal 0 0 51 := ⟨data51,rfl,rfl,sharedCharacters,corners,checked51⟩

def data52 : Proposal := ⟨0,52,85819629906222,81016710691309,90622549121135,0,0⟩
theorem checked52 : AcceptsUsing corners sharedCharacters (factor 0) data52 := by decide +kernel
def certificate52 : CheckedProposal 0 0 52 := ⟨data52,rfl,rfl,sharedCharacters,corners,checked52⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 48
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate48
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 49
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate49
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 50
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate50
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 51
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate51
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 52
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate52
          ·
            exact none

#print axioms checked48
#print axioms checked49
#print axioms checked50
#print axioms checked51
#print axioms checked52

end ABG4.R42SlopeReplayLeaves.G256R000C03
