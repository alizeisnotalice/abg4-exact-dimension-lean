module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R185C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data712 : Proposal := ⟨185,712,168091481181840,167331514820590,168851447543089,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 185 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨185,713,166902876498823,166141471891763,167664281105883,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 185 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨185,714,165716865728287,164954081723267,166479649733308,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 185 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨185,715,164533559938669,163769455313668,165297664563670,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 185 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨185,716,163353067856691,162587701240873,164118434472509,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 185 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨185,717,162175495727007,161408925521425,162942065932590,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 185 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨185,718,161000947176064,160233231474287,161768662877840,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 185 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨185,719,159829523080699,159060719589656,160598326571742,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 185 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 185 ∧ j = 712
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate712
  ·
    by_cases h : k = 2 ∧ i = 185 ∧ j = 713
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate713
    ·
      by_cases h : k = 2 ∧ i = 185 ∧ j = 714
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate714
      ·
        by_cases h : k = 2 ∧ i = 185 ∧ j = 715
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate715
        ·
          by_cases h : k = 2 ∧ i = 185 ∧ j = 716
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate716
          ·
            by_cases h : k = 2 ∧ i = 185 ∧ j = 717
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate717
            ·
              by_cases h : k = 2 ∧ i = 185 ∧ j = 718
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate718
              ·
                by_cases h : k = 2 ∧ i = 185 ∧ j = 719
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate719
                ·
                  exact none

#print axioms checked712
#print axioms checked713
#print axioms checked714
#print axioms checked715
#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R185C44
