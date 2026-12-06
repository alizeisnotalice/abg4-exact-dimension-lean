module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R176C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data710 : Proposal := ⟨176,710,168623536961262,167879299046529,169367774875996,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 176 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨176,711,167383115119894,166637322885955,168128907353834,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 176 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨176,712,166144947700697,165397663007748,166892232393646,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 176 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨176,713,164909169511569,164160454383025,165657884640112,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 176 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨176,714,163675913423101,162925829957113,164425996889088,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 176 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨176,715,162445310179951,161693920459431,163196699900472,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 176 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨176,716,161217488214387,160464854215842,161970122212933,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 176 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨176,717,159992573462728,159238756964235,160746389961222,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 176 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨176,718,158770689185445,158015751674114,159525626696776,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 176 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨176,719,157551955791653,156795958370910,158307953212397,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 176 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 176 ∧ j = 710
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate710
  ·
    by_cases h : k = 2 ∧ i = 176 ∧ j = 711
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate711
    ·
      by_cases h : k = 2 ∧ i = 176 ∧ j = 712
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate712
      ·
        by_cases h : k = 2 ∧ i = 176 ∧ j = 713
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate713
        ·
          by_cases h : k = 2 ∧ i = 176 ∧ j = 714
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate714
          ·
            by_cases h : k = 2 ∧ i = 176 ∧ j = 715
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate715
            ·
              by_cases h : k = 2 ∧ i = 176 ∧ j = 716
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate716
              ·
                by_cases h : k = 2 ∧ i = 176 ∧ j = 717
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate717
                ·
                  by_cases h : k = 2 ∧ i = 176 ∧ j = 718
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate718
                  ·
                    by_cases h : k = 2 ∧ i = 176 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R176C44
