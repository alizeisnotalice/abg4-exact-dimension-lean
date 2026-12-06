module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R207C46

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data736 : Proposal := ⟨207,736,150340977058928,149541738074643,151140216043214,0,0⟩
theorem checked736 : AcceptsUsing corners sharedCharacters (factor 2) data736 := by decide +kernel
def certificate736 : CheckedProposal 2 207 736 := ⟨data736,rfl,rfl,sharedCharacters,corners,checked736⟩

def data737 : Proposal := ⟨207,737,149338661372281,148538985926470,150138336818091,0,0⟩
theorem checked737 : AcceptsUsing corners sharedCharacters (factor 2) data737 := by decide +kernel
def certificate737 : CheckedProposal 2 207 737 := ⟨data737,rfl,rfl,sharedCharacters,corners,checked737⟩

def data738 : Proposal := ⟨207,738,148339742222783,147539664812869,149139819632698,0,0⟩
theorem checked738 : AcceptsUsing corners sharedCharacters (factor 2) data738 := by decide +kernel
def certificate738 : CheckedProposal 2 207 738 := ⟨data738,rfl,rfl,sharedCharacters,corners,checked738⟩

def data739 : Proposal := ⟨207,739,147344235954359,146543790136823,148144681771896,0,0⟩
theorem checked739 : AcceptsUsing corners sharedCharacters (factor 2) data739 := by decide +kernel
def certificate739 : CheckedProposal 2 207 739 := ⟨data739,rfl,rfl,sharedCharacters,corners,checked739⟩

def data740 : Proposal := ⟨207,740,146352156836572,145551375215137,147152938458007,0,0⟩
theorem checked740 : AcceptsUsing corners sharedCharacters (factor 2) data740 := by decide +kernel
def certificate740 : CheckedProposal 2 207 740 := ⟨data740,rfl,rfl,sharedCharacters,corners,checked740⟩

def data741 : Proposal := ⟨207,741,145363517109740,144562431325863,146164602893617,0,0⟩
theorem checked741 : AcceptsUsing corners sharedCharacters (factor 2) data741 := by decide +kernel
def certificate741 : CheckedProposal 2 207 741 := ⟨data741,rfl,rfl,sharedCharacters,corners,checked741⟩

def data742 : Proposal := ⟨207,742,144378327033768,143576967759455,145179686308081,0,0⟩
theorem checked742 : AcceptsUsing corners sharedCharacters (factor 2) data742 := by decide +kernel
def certificate742 : CheckedProposal 2 207 742 := ⟨data742,rfl,rfl,sharedCharacters,corners,checked742⟩

def data743 : Proposal := ⟨207,743,143396594940548,142594991873470,144198198007626,0,0⟩
theorem checked743 : AcceptsUsing corners sharedCharacters (factor 2) data743 := by decide +kernel
def certificate743 : CheckedProposal 2 207 743 := ⟨data743,rfl,rfl,sharedCharacters,corners,checked743⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 207 ∧ j = 736
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate736
  ·
    by_cases h : k = 2 ∧ i = 207 ∧ j = 737
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate737
    ·
      by_cases h : k = 2 ∧ i = 207 ∧ j = 738
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate738
      ·
        by_cases h : k = 2 ∧ i = 207 ∧ j = 739
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate739
        ·
          by_cases h : k = 2 ∧ i = 207 ∧ j = 740
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate740
          ·
            by_cases h : k = 2 ∧ i = 207 ∧ j = 741
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate741
            ·
              by_cases h : k = 2 ∧ i = 207 ∧ j = 742
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate742
              ·
                by_cases h : k = 2 ∧ i = 207 ∧ j = 743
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

end ABG4.R42SlopeReplayLeaves.G1024R207C46
