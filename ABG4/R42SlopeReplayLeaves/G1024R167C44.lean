module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R167C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data708 : Proposal := ⟨167,708,170012224335839,169287226576964,170737222094713,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 167 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨167,709,168722984154551,167996304119484,169449664189617,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 167 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨167,710,167435447028701,166707147895069,168163746162333,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 167 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨167,711,166149769253595,165419914650741,166879623856449,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 167 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨167,712,164866105951361,164134759868641,165597452034080,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 167 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨167,713,163584610844192,162851837536391,164317384151994,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 167 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨167,714,162305436026209,161571299916358,163039572136059,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 167 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨167,715,161028731734778,160293297314724,161764166154832,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 167 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨167,716,159754646122200,159017977851244,160491314393156,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 167 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨167,717,158483325028664,157745487230666,159221162826661,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 167 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨167,718,157214911757422,156475968516746,157953854998098,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 167 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨167,719,155949546853134,155209561909841,156689531796427,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 167 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 167 ∧ j = 708
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate708
  ·
    by_cases h : k = 2 ∧ i = 167 ∧ j = 709
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate709
    ·
      by_cases h : k = 2 ∧ i = 167 ∧ j = 710
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate710
      ·
        by_cases h : k = 2 ∧ i = 167 ∧ j = 711
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate711
        ·
          by_cases h : k = 2 ∧ i = 167 ∧ j = 712
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate712
          ·
            by_cases h : k = 2 ∧ i = 167 ∧ j = 713
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate713
            ·
              by_cases h : k = 2 ∧ i = 167 ∧ j = 714
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate714
              ·
                by_cases h : k = 2 ∧ i = 167 ∧ j = 715
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate715
                ·
                  by_cases h : k = 2 ∧ i = 167 ∧ j = 716
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate716
                  ·
                    by_cases h : k = 2 ∧ i = 167 ∧ j = 717
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate717
                    ·
                      by_cases h : k = 2 ∧ i = 167 ∧ j = 718
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate718
                      ·
                        by_cases h : k = 2 ∧ i = 167 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R167C44
