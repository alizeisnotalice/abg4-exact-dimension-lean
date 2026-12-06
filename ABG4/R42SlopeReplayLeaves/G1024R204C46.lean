module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R204C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨204,736,148823031756199,148025391389569,149620672122830,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 204 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨204,737,147807871629228,147009831661126,148605911597330,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 204 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨204,738,146796252225427,145997847666137,147594656784717,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 204 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨204,739,145788190977690,144989455820307,146586926135074,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 204 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨204,740,144783703042864,143984670250692,145582735835037,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 204 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨204,741,143782801348557,142983502845076,144582099852039,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 204 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def data742 : Proposal := ⟨204,742,142785496644138,141985963305515,143585029982761,0,0⟩
theorem checked742 : AcceptsUsing corners sharedCharacters (factor 2) data742 := by decide +kernel
def certificate742 : CheckedProposal 2 204 742 := ⟨data742,rfl,rfl,sharedCharacters,corners,checked742⟩

def data743 : Proposal := ⟨204,743,141791797555750,140992059205904,142591535905596,0,0⟩
theorem checked743 : AcceptsUsing corners sharedCharacters (factor 2) data743 := by decide +kernel
def certificate743 : CheckedProposal 2 204 743 := ⟨data743,rfl,rfl,sharedCharacters,corners,checked743⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 204 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 204 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 204 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 204 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 204 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 204 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              by_cases h : k = 2 ∧ i = 204 ∧ j = 742
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate742
              ·
                by_cases h : k = 2 ∧ i = 204 ∧ j = 743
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

end ABG4.R42SlopeReplayLeaves.G1024R204C46
