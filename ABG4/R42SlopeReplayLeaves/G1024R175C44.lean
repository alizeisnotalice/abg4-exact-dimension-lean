module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R175C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data708 : Proposal := ⟨175,708,170955257042373,170215928218461,171694585866286,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 175 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨175,709,169705650349352,168964643768624,170446656930081,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 175 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨175,710,168457999092093,167715376294972,169200621889214,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 175 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨175,711,167212443475431,166468266349004,167956620601858,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 175 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨175,712,165969122180678,165223452873142,166714791488215,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 175 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨175,713,164728172170609,163981073003561,165475271337658,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 175 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨175,714,163489728494959,162741261873809,164238195116109,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 175 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨175,715,162253924097184,161504152419996,163003695774372,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 175 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨175,716,161020889623226,160269875188294,161771904058158,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 175 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨175,717,159790753233053,159038558145556,160542948320550,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 175 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨175,718,158563640415732,157810326493808,159316954337657,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 175 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨175,719,157339673808813,156585302489401,158094045128224,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 175 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 175 ∧ j = 708
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate708
  ·
    by_cases h : k = 2 ∧ i = 175 ∧ j = 709
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate709
    ·
      by_cases h : k = 2 ∧ i = 175 ∧ j = 710
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate710
      ·
        by_cases h : k = 2 ∧ i = 175 ∧ j = 711
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate711
        ·
          by_cases h : k = 2 ∧ i = 175 ∧ j = 712
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate712
          ·
            by_cases h : k = 2 ∧ i = 175 ∧ j = 713
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate713
            ·
              by_cases h : k = 2 ∧ i = 175 ∧ j = 714
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate714
              ·
                by_cases h : k = 2 ∧ i = 175 ∧ j = 715
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate715
                ·
                  by_cases h : k = 2 ∧ i = 175 ∧ j = 716
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate716
                  ·
                    by_cases h : k = 2 ∧ i = 175 ∧ j = 717
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate717
                    ·
                      by_cases h : k = 2 ∧ i = 175 ∧ j = 718
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate718
                      ·
                        by_cases h : k = 2 ∧ i = 175 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R175C44
