module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R180C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data710 : Proposal := ⟨180,710,169367296681651,168617006509345,170117586853956,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 180 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨180,711,168147605339531,167395760549202,168899450129861,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 180 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨180,712,166930232954923,166176894135981,167683571773864,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 180 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨180,713,165715305665623,164960533533121,166470077798125,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 180 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨180,714,164502947599135,163746802909974,165259092288295,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 180 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨180,715,163293280702602,162535824170545,164050737234660,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 180 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨180,716,162086424575438,161327716785205,162845132365671,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 180 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨180,717,160882496305280,160122597626027,161642394984533,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 180 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨180,718,159681610307959,158920580806469,160442639809448,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 180 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨180,719,158483878172097,157721777525986,159245978818208,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 180 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 180 ∧ j = 710
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate710
  ·
    by_cases h : k = 2 ∧ i = 180 ∧ j = 711
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate711
    ·
      by_cases h : k = 2 ∧ i = 180 ∧ j = 712
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate712
      ·
        by_cases h : k = 2 ∧ i = 180 ∧ j = 713
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate713
        ·
          by_cases h : k = 2 ∧ i = 180 ∧ j = 714
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate714
          ·
            by_cases h : k = 2 ∧ i = 180 ∧ j = 715
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate715
            ·
              by_cases h : k = 2 ∧ i = 180 ∧ j = 716
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate716
              ·
                by_cases h : k = 2 ∧ i = 180 ∧ j = 717
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate717
                ·
                  by_cases h : k = 2 ∧ i = 180 ∧ j = 718
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate718
                  ·
                    by_cases h : k = 2 ∧ i = 180 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R180C44
