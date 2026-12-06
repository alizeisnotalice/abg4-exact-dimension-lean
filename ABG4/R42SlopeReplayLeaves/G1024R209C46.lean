module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R209C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨209,736,151379219529703,150579107219825,152179331839580,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 209 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨209,737,150385344427276,149584770475307,151185918379245,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 209 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨209,738,149394769473410,148593768017183,150195770929638,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 209 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨209,739,148407510380211,147606114666491,149208906093931,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 209 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨209,740,147423580914964,146621823288147,148225338541782,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 209 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨209,741,146442992944095,145640904837067,147245081051123,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 209 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def data742 : Proposal := ⟨209,742,145465756480545,144663368407706,146268144553383,0,0⟩
theorem checked742 : AcceptsUsing corners sharedCharacters (factor 2) data742 := by decide +kernel
def certificate742 : CheckedProposal 2 209 742 := ⟨data742,rfl,rfl,sharedCharacters,corners,checked742⟩

def data743 : Proposal := ⟨209,743,144491879734441,143689221286890,145294538181993,0,0⟩
theorem checked743 : AcceptsUsing corners sharedCharacters (factor 2) data743 := by decide +kernel
def certificate743 : CheckedProposal 2 209 743 := ⟨data743,rfl,rfl,sharedCharacters,corners,checked743⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 209 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 209 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 209 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 209 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 209 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 209 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              by_cases h : k = 2 ∧ i = 209 ∧ j = 742
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate742
              ·
                by_cases h : k = 2 ∧ i = 209 ∧ j = 743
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

end ABG4.R42SlopeReplayLeaves.G1024R209C46
