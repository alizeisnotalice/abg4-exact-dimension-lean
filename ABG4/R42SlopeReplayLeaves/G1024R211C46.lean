module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R211C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨211,736,152437575046414,151636740789856,153238409302973,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 211 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨211,737,151452044327404,150650722794337,152253365860471,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 211 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨211,738,150469717396157,149667942350495,151271492441819,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 211 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨211,739,149490609402642,148688413766234,150292805039050,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 211 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨211,740,148514733677550,147712149519393,149317317835708,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 211 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨211,741,147542101775082,146739160302553,148345043247610,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 211 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def data742 : Proposal := ⟨211,742,146572723518882,145769455070997,147375991966767,0,0⟩
theorem checked742 : AcceptsUsing corners sharedCharacters (factor 2) data742 := by decide +kernel
def certificate742 : CheckedProposal 2 211 742 := ⟨data742,rfl,rfl,sharedCharacters,corners,checked742⟩

def data743 : Proposal := ⟨211,743,145606607051013,144803041093688,146410173008338,0,0⟩
theorem checked743 : AcceptsUsing corners sharedCharacters (factor 2) data743 := by decide +kernel
def certificate743 : CheckedProposal 2 211 743 := ⟨data743,rfl,rfl,sharedCharacters,corners,checked743⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 211 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 211 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 211 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 211 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 211 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 211 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              by_cases h : k = 2 ∧ i = 211 ∧ j = 742
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate742
              ·
                by_cases h : k = 2 ∧ i = 211 ∧ j = 743
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate743
                ·
                  exact none

#print axioms checked736
#print axioms checked737
#print axioms checked738
#print axioms checked739
#print axioms checked740
#print axioms checked741
#print axioms checked742
#print axioms checked743

end ABG4.R42SlopeReplayLeaves.G1024R211C46
