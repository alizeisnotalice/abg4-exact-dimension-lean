module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R164C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data708 : Proposal := ⟨164,708,169798427747786,169079412639766,170517442855807,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 164 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨164,709,168494919279032,167774220234277,169215618323787,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 164 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨164,710,167192992590122,166470673169379,167915312010864,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 164 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨164,711,165892809578328,165168933836408,166616685320247,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 164 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨164,712,164594531138316,163869163530790,165319898745841,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 164 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨164,713,163298316925029,162571522211762,164025111638296,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 164 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨164,714,162004325114312,161276168260111,162732481968514,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 164 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨164,715,160712712162164,159983258234893,161442166089434,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 164 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨164,716,159423632563539,158692946630045,160154318497033,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 164 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨164,717,158137238611690,157405385631912,158869091591468,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 164 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨164,718,156853680159019,156120724878700,157586635439337,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 164 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨164,719,155573104380461,154839111222866,156307097538055,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 164 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 164 ∧ j = 708
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate708
  ·
    by_cases h : k = 2 ∧ i = 164 ∧ j = 709
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate709
    ·
      by_cases h : k = 2 ∧ i = 164 ∧ j = 710
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate710
      ·
        by_cases h : k = 2 ∧ i = 164 ∧ j = 711
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate711
        ·
          by_cases h : k = 2 ∧ i = 164 ∧ j = 712
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate712
          ·
            by_cases h : k = 2 ∧ i = 164 ∧ j = 713
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate713
            ·
              by_cases h : k = 2 ∧ i = 164 ∧ j = 714
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate714
              ·
                by_cases h : k = 2 ∧ i = 164 ∧ j = 715
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate715
                ·
                  by_cases h : k = 2 ∧ i = 164 ∧ j = 716
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate716
                  ·
                    by_cases h : k = 2 ∧ i = 164 ∧ j = 717
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate717
                    ·
                      by_cases h : k = 2 ∧ i = 164 ∧ j = 718
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate718
                      ·
                        by_cases h : k = 2 ∧ i = 164 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R164C44
