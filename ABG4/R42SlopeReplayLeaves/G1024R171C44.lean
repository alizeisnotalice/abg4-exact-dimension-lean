module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R171C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data708 : Proposal := ⟨171,708,170416581141780,169684112462093,171149049821467,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 171 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨171,709,169146899755702,168412751065103,169881048446302,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 171 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨171,710,167879060530776,167143294297446,168614826764106,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 171 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨171,711,166613211889088,165875890978762,167350532799414,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 171 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨171,712,165349500885102,164610688472124,166088313298080,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 171 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨171,713,164088072994173,163347832470032,164828313518314,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 171 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨171,714,162829071900702,162087466780355,163570677021049,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 171 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨171,715,161572639286742,160829733113024,162315545460461,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 171 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨171,716,160318914621875,159574770868342,161063058375408,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 171 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨171,717,159068034955200,158322716927746,159813352982654,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 171 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨171,718,157820134710301,157073705447935,158566563972666,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 171 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨171,719,156575345484045,155827867659189,157322823308900,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 171 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 171 ∧ j = 708
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate708
  ·
    by_cases h : k = 2 ∧ i = 171 ∧ j = 709
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate709
    ·
      by_cases h : k = 2 ∧ i = 171 ∧ j = 710
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate710
      ·
        by_cases h : k = 2 ∧ i = 171 ∧ j = 711
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate711
        ·
          by_cases h : k = 2 ∧ i = 171 ∧ j = 712
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate712
          ·
            by_cases h : k = 2 ∧ i = 171 ∧ j = 713
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate713
            ·
              by_cases h : k = 2 ∧ i = 171 ∧ j = 714
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate714
              ·
                by_cases h : k = 2 ∧ i = 171 ∧ j = 715
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate715
                ·
                  by_cases h : k = 2 ∧ i = 171 ∧ j = 716
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate716
                  ·
                    by_cases h : k = 2 ∧ i = 171 ∧ j = 717
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate717
                    ·
                      by_cases h : k = 2 ∧ i = 171 ∧ j = 718
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate718
                      ·
                        by_cases h : k = 2 ∧ i = 171 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R171C44
