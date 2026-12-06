module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R198C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨198,736,145938888331862,145145506459430,146732270204294,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 198 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨198,737,144897367188150,144103655830495,145691078545805,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 198 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨198,738,143859670988229,143065666089557,144653675886901,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 198 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨198,739,142825819915048,142031556245910,143620083584186,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 198 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨198,740,141795831446757,141001342589867,142590320303646,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 198 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨198,741,140769720406539,139975038745670,141564402067409,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 198 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 198 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 198 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 198 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 198 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 198 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 198 ∧ j = 741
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

end ABG4.R42SlopeReplayLeaves.G1024R198C46
