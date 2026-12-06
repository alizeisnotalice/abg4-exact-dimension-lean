module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R189C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data714 : Proposal := ⟨189,714,166826346307878,166059017800735,167593674815021,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 189 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨189,715,165664179263220,164895521681160,166432836845281,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 189 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨189,716,164504803372962,163734873629479,165274733116444,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 189 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨189,717,163348316485297,162577171262269,164119461708326,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 189 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨189,718,162194813906218,161422509580586,162967118231849,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 189 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨189,719,161044388286064,160270980856834,161817795715295,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 189 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 189 ∧ j = 714
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate714
  ·
    by_cases h : k = 2 ∧ i = 189 ∧ j = 715
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate715
    ·
      by_cases h : k = 2 ∧ i = 189 ∧ j = 716
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate716
      ·
        by_cases h : k = 2 ∧ i = 189 ∧ j = 717
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate717
        ·
          by_cases h : k = 2 ∧ i = 189 ∧ j = 718
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate718
          ·
            by_cases h : k = 2 ∧ i = 189 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R189C44
