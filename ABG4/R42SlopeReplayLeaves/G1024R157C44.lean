module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R157C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data706 : Proposal := ⟨157,706,172274820677508,171563251816472,172986389538543,0,0⟩
theorem checked706 : AcceptsUsing corners sharedCharacters (factor 2) data706 := by decide +kernel
def certificate706 : CheckedProposal 2 157 706 := ⟨data706,rfl,rfl,sharedCharacters,corners,checked706⟩

def data707 : Proposal := ⟨157,707,170937651308817,170228719492097,171646583125538,0,0⟩
theorem checked707 : AcceptsUsing corners sharedCharacters (factor 2) data707 := by decide +kernel
def certificate707 : CheckedProposal 2 157 707 := ⟨data707,rfl,rfl,sharedCharacters,corners,checked707⟩

def data708 : Proposal := ⟨157,708,169601377719085,168895204718641,170307550719528,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 157 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨157,709,168266173856117,167560589910511,168971757801723,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 157 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨157,710,166932213635080,166225006094202,167639421175959,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 157 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨157,711,165599670693727,164890904098357,166308437289097,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 157 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨157,712,164268718141382,163558457533477,164978978749288,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 157 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨157,713,162939528302501,162227839126051,163651217478951,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 157 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨157,714,161612272455652,160899220453992,162325324457312,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 157 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨157,715,160287120568868,159572771678761,161001469458975,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 157 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨157,716,158964241032354,158248661275219,159679820789489,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 157 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨157,717,157643800389591,156927055760256,158360545018926,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 157 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨157,718,156325963067942,155608119421335,157043806714549,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 157 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨157,719,155010891109876,154292014046121,155729768173632,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 157 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 157 ∧ j = 706
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate706
  ·
    by_cases h : k = 2 ∧ i = 157 ∧ j = 707
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate707
    ·
      by_cases h : k = 2 ∧ i = 157 ∧ j = 708
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate708
      ·
        by_cases h : k = 2 ∧ i = 157 ∧ j = 709
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate709
        ·
          by_cases h : k = 2 ∧ i = 157 ∧ j = 710
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate710
          ·
            by_cases h : k = 2 ∧ i = 157 ∧ j = 711
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate711
            ·
              by_cases h : k = 2 ∧ i = 157 ∧ j = 712
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate712
              ·
                by_cases h : k = 2 ∧ i = 157 ∧ j = 713
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate713
                ·
                  by_cases h : k = 2 ∧ i = 157 ∧ j = 714
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate714
                  ·
                    by_cases h : k = 2 ∧ i = 157 ∧ j = 715
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate715
                    ·
                      by_cases h : k = 2 ∧ i = 157 ∧ j = 716
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate716
                      ·
                        by_cases h : k = 2 ∧ i = 157 ∧ j = 717
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate717
                        ·
                          by_cases h : k = 2 ∧ i = 157 ∧ j = 718
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate718
                          ·
                            by_cases h : k = 2 ∧ i = 157 ∧ j = 719
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate719
                            ·
                              exact none

#print axioms checked706
#print axioms checked707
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

end ABG4.R42SlopeReplayLeaves.G1024R157C44
