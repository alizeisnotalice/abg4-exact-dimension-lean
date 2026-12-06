module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R210C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨210,736,151905931387220,151105439328810,152706423445630,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 210 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨210,737,150916240396033,150115273933314,151717206858752,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 210 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨210,738,149929801357130,149128394442773,150731208271487,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 210 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨210,739,148946629693131,148144815413353,149748443972908,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 210 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨210,740,147966738945111,147164549508633,148768928381588,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 210 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨210,741,146990140815969,146187607545063,147792674086876,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 210 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def data742 : Proposal := ⟨210,742,146016845217091,145213998540713,146819691893468,0,0⟩
theorem checked742 : AcceptsUsing corners sharedCharacters (factor 2) data742 := by decide +kernel
def certificate742 : CheckedProposal 2 210 742 := ⟨data742,rfl,rfl,sharedCharacters,corners,checked742⟩

def data743 : Proposal := ⟨210,743,145046860318157,144243729767173,145849990869142,0,0⟩
theorem checked743 : AcceptsUsing corners sharedCharacters (factor 2) data743 := by decide +kernel
def certificate743 : CheckedProposal 2 210 743 := ⟨data743,rfl,rfl,sharedCharacters,corners,checked743⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 210 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 210 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 210 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 210 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 210 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 210 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              by_cases h : k = 2 ∧ i = 210 ∧ j = 742
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate742
              ·
                by_cases h : k = 2 ∧ i = 210 ∧ j = 743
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

end ABG4.R42SlopeReplayLeaves.G1024R210C46
