module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R169C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data708 : Proposal := ⟨169,708,170197461789116,169468654331562,170926269246670,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 169 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨169,709,168917930054117,168187441449343,169648418658891,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 169 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨169,710,167640174164414,166908067263271,168372281065558,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 169 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨169,711,166364346529720,165630684607325,167098008452115,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 169 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨169,712,165090598284554,164355444949885,165825751619224,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 169 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨169,713,163819079068951,163082498171733,164555659966168,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 169 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨169,714,162549936808298,161811992343502,163287881273095,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 169 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨169,715,161283317493165,160544073503405,162022561482924,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 169 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨169,716,160019364959955,159278885436164,160759844483746,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 169 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨169,717,158758220673295,158016569454013,159499871892577,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 169 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨169,718,157500023511023,156757264180688,158242782841358,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 169 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨169,719,156244909552718,155501105339355,156988713766081,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 169 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 169 ∧ j = 708
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate708
  ·
    by_cases h : k = 2 ∧ i = 169 ∧ j = 709
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate709
    ·
      by_cases h : k = 2 ∧ i = 169 ∧ j = 710
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate710
      ·
        by_cases h : k = 2 ∧ i = 169 ∧ j = 711
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate711
        ·
          by_cases h : k = 2 ∧ i = 169 ∧ j = 712
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate712
          ·
            by_cases h : k = 2 ∧ i = 169 ∧ j = 713
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate713
            ·
              by_cases h : k = 2 ∧ i = 169 ∧ j = 714
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate714
              ·
                by_cases h : k = 2 ∧ i = 169 ∧ j = 715
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate715
                ·
                  by_cases h : k = 2 ∧ i = 169 ∧ j = 716
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate716
                  ·
                    by_cases h : k = 2 ∧ i = 169 ∧ j = 717
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate717
                    ·
                      by_cases h : k = 2 ∧ i = 169 ∧ j = 718
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate718
                      ·
                        by_cases h : k = 2 ∧ i = 169 ∧ j = 719
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate719
                        ·
                          exact none

#print axioms checked708
#print axioms checked709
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

end ABG4.R42SlopeReplayLeaves.G1024R169C44
