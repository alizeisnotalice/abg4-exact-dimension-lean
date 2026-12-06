module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R179C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data710 : Proposal := ⟨179,710,169169231740672,168420392694253,169918070787090,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 179 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨179,711,167944331512445,167193937975795,168694725049094,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 179 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨179,712,166721736454216,165969849351755,167473623556678,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 179 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨179,713,165501574875293,164748255265992,166254894484593,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 179 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨179,714,164283973089394,163529282081787,165038664097001,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 179 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨179,715,163069055239951,162313053905854,163825056574048,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 179 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨179,716,161856943127974,161099692415241,162614193840708,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 179 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨179,717,160647756043167,159889316687760,161406195398574,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 179 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨179,718,159441610598965,158682043036696,160201178161234,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 179 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨179,719,158238620572177,157477984850405,158999256293949,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 179 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 179 ∧ j = 710
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate710
  ·
    by_cases h : k = 2 ∧ i = 179 ∧ j = 711
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate711
    ·
      by_cases h : k = 2 ∧ i = 179 ∧ j = 712
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate712
      ·
        by_cases h : k = 2 ∧ i = 179 ∧ j = 713
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate713
        ·
          by_cases h : k = 2 ∧ i = 179 ∧ j = 714
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate714
          ·
            by_cases h : k = 2 ∧ i = 179 ∧ j = 715
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate715
            ·
              by_cases h : k = 2 ∧ i = 179 ∧ j = 716
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate716
              ·
                by_cases h : k = 2 ∧ i = 179 ∧ j = 717
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate717
                ·
                  by_cases h : k = 2 ∧ i = 179 ∧ j = 718
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate718
                  ·
                    by_cases h : k = 2 ∧ i = 179 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R179C44
