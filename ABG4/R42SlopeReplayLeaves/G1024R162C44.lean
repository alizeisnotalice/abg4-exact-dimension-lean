module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R162C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data706 : Proposal := ⟨162,706,172328309016222,171617012393071,173039605639373,0,0⟩
theorem checked706 : AcceptsUsing corners sharedCharacters (factor 2) data706 := by decide +kernel
def certificate706 : CheckedProposal 2 162 706 := ⟨data706,rfl,rfl,sharedCharacters,corners,checked706⟩

def data707 : Proposal := ⟨162,707,171013016170527,170299908976010,171726123365043,0,0⟩
theorem checked707 : AcceptsUsing corners sharedCharacters (factor 2) data707 := by decide +kernel
def certificate707 : CheckedProposal 2 162 707 := ⟨data707,rfl,rfl,sharedCharacters,corners,checked707⟩

def data708 : Proposal := ⟨162,708,169698883678236,168984028342584,170413739013889,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 162 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨162,709,168386078037953,167669537691426,169102618384479,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 162 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨162,710,167074765345419,166356603731697,167792926959141,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 162 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨162,711,165765111058431,165045392444119,166484829672743,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 162 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨162,712,164457279757194,163736068837693,165178490676695,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 162 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨162,713,163151434900939,162428796702963,163874073098914,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 162 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨162,714,161847738581643,161123738362661,162571738800625,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 162 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨162,715,160546351275778,159821054420722,161271648130833,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 162 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨162,716,159247431595026,158520903510629,159973959679424,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 162 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨162,717,157951136036972,157223442044099,158678830029844,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 162 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨162,718,156657618736787,155928823961205,157386413512370,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 162 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨162,719,155367031220967,154637200482935,156096861959000,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 162 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 162 ∧ j = 706
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate706
  ·
    by_cases h : k = 2 ∧ i = 162 ∧ j = 707
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate707
    ·
      by_cases h : k = 2 ∧ i = 162 ∧ j = 708
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate708
      ·
        by_cases h : k = 2 ∧ i = 162 ∧ j = 709
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate709
        ·
          by_cases h : k = 2 ∧ i = 162 ∧ j = 710
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate710
          ·
            by_cases h : k = 2 ∧ i = 162 ∧ j = 711
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate711
            ·
              by_cases h : k = 2 ∧ i = 162 ∧ j = 712
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate712
              ·
                by_cases h : k = 2 ∧ i = 162 ∧ j = 713
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate713
                ·
                  by_cases h : k = 2 ∧ i = 162 ∧ j = 714
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate714
                  ·
                    by_cases h : k = 2 ∧ i = 162 ∧ j = 715
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate715
                    ·
                      by_cases h : k = 2 ∧ i = 162 ∧ j = 716
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate716
                      ·
                        by_cases h : k = 2 ∧ i = 162 ∧ j = 717
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate717
                        ·
                          by_cases h : k = 2 ∧ i = 162 ∧ j = 718
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate718
                          ·
                            by_cases h : k = 2 ∧ i = 162 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R162C44
