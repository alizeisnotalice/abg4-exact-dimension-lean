module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R184C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data712 : Proposal := ⟨184,712,167843630338838,167084904566847,168602356110829,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 184 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨184,713,166649745594317,165889582684690,167409908503943,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 184 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨184,714,165458452734102,164696911935681,166219993532524,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 184 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨184,715,164269864983710,163507005480099,165032724487321,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 184 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨184,716,163084093221602,162319974050816,163848212392389,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 184 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨184,717,161901245834192,161135925807887,162666565860496,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 184 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨184,718,160721428575028,159954966197636,161487890952420,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 184 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨184,719,159544744428729,158777197816749,160312291040709,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 184 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 184 ∧ j = 712
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate712
  ·
    by_cases h : k = 2 ∧ i = 184 ∧ j = 713
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate713
    ·
      by_cases h : k = 2 ∧ i = 184 ∧ j = 714
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate714
      ·
        by_cases h : k = 2 ∧ i = 184 ∧ j = 715
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate715
        ·
          by_cases h : k = 2 ∧ i = 184 ∧ j = 716
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate716
          ·
            by_cases h : k = 2 ∧ i = 184 ∧ j = 717
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate717
            ·
              by_cases h : k = 2 ∧ i = 184 ∧ j = 718
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate718
              ·
                by_cases h : k = 2 ∧ i = 184 ∧ j = 719
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate719
                ·
                  exact none

#print axioms checked712
#print axioms checked713
#print axioms checked714
#print axioms checked715
#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R184C44
