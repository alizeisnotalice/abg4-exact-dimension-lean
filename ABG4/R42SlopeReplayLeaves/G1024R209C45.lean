module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R209C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data730 : Proposal := ⟨209,730,157410638948123,156614061321221,158207216575025,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 209 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨209,731,156397406433715,155600144527647,157194668339783,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 209 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨209,732,155387336956470,154589429898719,156185244014221,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 209 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨209,733,154380458612705,153581944752054,155178972473357,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 209 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨209,734,153376797369057,152577714251695,154175880486418,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 209 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨209,735,152376377083373,151576761431029,153175992735717,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 209 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 209 ∧ j = 730
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate730
  ·
    by_cases h : k = 2 ∧ i = 209 ∧ j = 731
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate731
    ·
      by_cases h : k = 2 ∧ i = 209 ∧ j = 732
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate732
      ·
        by_cases h : k = 2 ∧ i = 209 ∧ j = 733
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate733
        ·
          by_cases h : k = 2 ∧ i = 209 ∧ j = 734
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate734
          ·
            by_cases h : k = 2 ∧ i = 209 ∧ j = 735
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate735
            ·
              exact none

#print axioms checked730
#print axioms checked731
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R209C45
