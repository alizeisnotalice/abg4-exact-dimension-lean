module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R014C03

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data61 : Proposal := ⟨14,61,187476052843581,182482597597456,192469508089705,0,0⟩
theorem checked61 : AcceptsUsing corners sharedCharacters (factor 0) data61 := by decide +kernel
def certificate61 : CheckedProposal 0 14 61 := ⟨data61,rfl,rfl,sharedCharacters,corners,checked61⟩

def data62 : Proposal := ⟨14,62,193313134013220,188385204125582,198241063900858,0,0⟩
theorem checked62 : AcceptsUsing corners sharedCharacters (factor 0) data62 := by decide +kernel
def certificate62 : CheckedProposal 0 14 62 := ⟨data62,rfl,rfl,sharedCharacters,corners,checked62⟩

def data63 : Proposal := ⟨14,63,199071599873298,194215143587032,203928056159564,0,0⟩
theorem checked63 : AcceptsUsing corners sharedCharacters (factor 0) data63 := by decide +kernel
def certificate63 : CheckedProposal 0 14 63 := ⟨data63,rfl,rfl,sharedCharacters,corners,checked63⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 14 ∧ j = 61
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate61
  ·
    by_cases h : k = 0 ∧ i = 14 ∧ j = 62
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate62
    ·
      by_cases h : k = 0 ∧ i = 14 ∧ j = 63
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate63
      ·
        exact none

#print axioms checked61
#print axioms checked62
#print axioms checked63

end ABG4.R42SlopeReplayLeaves.G256R014C03
