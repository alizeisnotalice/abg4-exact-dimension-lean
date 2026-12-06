module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R201C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨201,736,147354765622390,146559075909445,148150455335336,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 201 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨201,737,146326537637626,145530484010775,147122591264477,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 201 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨201,738,145301993435987,144505611387349,146098375484626,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 201 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨201,739,144281151724081,143484475650890,145077827797272,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 201 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨201,740,143264028722183,142467091913413,144060965530953,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 201 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨201,741,142250638212641,141453472838432,143047803586851,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 201 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 201 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 201 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 201 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 201 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 201 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 201 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              exact none

#print axioms checked736
#print axioms checked737
#print axioms checked738
#print axioms checked739
#print axioms checked740
#print axioms checked741

end ABG4.R42SlopeReplayLeaves.G1024R201C46
