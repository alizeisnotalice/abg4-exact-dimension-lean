module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R182C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data710 : Proposal := ⟨182,710,169787305141288,169034238442328,170540371840247,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 182 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨182,711,168578075148574,167823453463075,169332696834072,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 182 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨182,712,167371187110075,166615070324420,168127303895729,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 182 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨182,713,166166762822991,165409210932332,166924314713649,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 182 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨182,714,164964922051612,164205995078572,165723849024652,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 182 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨182,715,163765782366503,163005540278801,164526024454205,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 182 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨182,716,162569458986572,161807961613865,163330956359280,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 182 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨182,717,161376064624638,160613371574858,162138757674418,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 182 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨182,718,160185709337099,159421879912588,160949538761610,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 182 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨182,719,158998500378322,158233593492073,159763407264572,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 182 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 182 ∧ j = 710
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate710
  ·
    by_cases h : k = 2 ∧ i = 182 ∧ j = 711
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate711
    ·
      by_cases h : k = 2 ∧ i = 182 ∧ j = 712
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate712
      ·
        by_cases h : k = 2 ∧ i = 182 ∧ j = 713
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate713
        ·
          by_cases h : k = 2 ∧ i = 182 ∧ j = 714
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate714
          ·
            by_cases h : k = 2 ∧ i = 182 ∧ j = 715
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate715
            ·
              by_cases h : k = 2 ∧ i = 182 ∧ j = 716
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate716
              ·
                by_cases h : k = 2 ∧ i = 182 ∧ j = 717
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate717
                ·
                  by_cases h : k = 2 ∧ i = 182 ∧ j = 718
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate718
                  ·
                    by_cases h : k = 2 ∧ i = 182 ∧ j = 719
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate719
                    ·
                      exact none

#print axioms checked710
#print axioms checked711
#print axioms checked712
#print axioms checked713
#print axioms checked714
#print axioms checked715
#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R182C44
