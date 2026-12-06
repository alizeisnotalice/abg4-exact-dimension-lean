module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R178C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data710 : Proposal := ⟨178,710,168979210287237,168231863881705,169726556692768,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 178 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨178,711,167749117673261,167000216869157,168498018477365,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 178 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨178,712,166521314889411,165770920934792,167271708844029,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 178 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨178,713,165295932415026,164544106701741,166047758128311,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 178 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨178,714,164073098750902,163319902728410,164826294773395,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 178 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨178,715,162852940239943,162098435327778,163607445152107,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 178 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨178,716,161635580890253,160879828389449,162391333391056,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 178 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨178,717,160421142201384,159664203205164,161178081197604,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 178 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨178,718,159209742994417,158451678298487,159967807690348,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 178 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨178,719,158001499246593,157242369259353,158760629233833,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 178 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 178 ∧ j = 710
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate710
  ·
    by_cases h : k = 2 ∧ i = 178 ∧ j = 711
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate711
    ·
      by_cases h : k = 2 ∧ i = 178 ∧ j = 712
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate712
      ·
        by_cases h : k = 2 ∧ i = 178 ∧ j = 713
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate713
        ·
          by_cases h : k = 2 ∧ i = 178 ∧ j = 714
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate714
          ·
            by_cases h : k = 2 ∧ i = 178 ∧ j = 715
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate715
            ·
              by_cases h : k = 2 ∧ i = 178 ∧ j = 716
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate716
              ·
                by_cases h : k = 2 ∧ i = 178 ∧ j = 717
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate717
                ·
                  by_cases h : k = 2 ∧ i = 178 ∧ j = 718
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate718
                  ·
                    by_cases h : k = 2 ∧ i = 178 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R178C44
