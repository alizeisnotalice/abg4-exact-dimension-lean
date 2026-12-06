module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R204C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data726 : Proposal := ⟨204,726,159163839116472,158372330082373,159955348150572,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 204 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨204,727,158114755658286,157322445531406,158907065785165,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 204 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨204,728,157068906391568,156275839115970,157861973667166,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 204 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨204,729,156026333064618,155232551827531,156820114301705,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 204 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨204,730,154987074940721,154192622136330,155781527745112,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 204 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨204,731,153951168796500,153156085991788,154746251601212,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 204 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨204,732,152918648925418,152122976828163,153714321022672,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 204 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨204,733,151889547146401,151093325575413,152685768717390,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 204 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨204,734,150863892817560,150067160675217,151660624959903,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 204 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨204,735,149841712854935,149044508102104,150638917607766,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 204 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 204 ∧ j = 726
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate726
  ·
    by_cases h : k = 2 ∧ i = 204 ∧ j = 727
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate727
    ·
      by_cases h : k = 2 ∧ i = 204 ∧ j = 728
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate728
      ·
        by_cases h : k = 2 ∧ i = 204 ∧ j = 729
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate729
        ·
          by_cases h : k = 2 ∧ i = 204 ∧ j = 730
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate730
          ·
            by_cases h : k = 2 ∧ i = 204 ∧ j = 731
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate731
            ·
              by_cases h : k = 2 ∧ i = 204 ∧ j = 732
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate732
              ·
                by_cases h : k = 2 ∧ i = 204 ∧ j = 733
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate733
                ·
                  by_cases h : k = 2 ∧ i = 204 ∧ j = 734
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate734
                  ·
                    by_cases h : k = 2 ∧ i = 204 ∧ j = 735
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate735
                    ·
                      exact none

#print axioms checked726
#print axioms checked727
#print axioms checked728
#print axioms checked729
#print axioms checked730
#print axioms checked731
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R204C45
