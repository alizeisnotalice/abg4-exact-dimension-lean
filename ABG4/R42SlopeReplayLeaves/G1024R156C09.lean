module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R156C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data156 : Proposal := ⟨156,156,166261350613232,164853098104722,167669603121742,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 2) data156 := by decide +kernel
def certificate156 : CheckedProposal 2 156 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨156,157,167599027428583,166191644788121,169006410069045,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 2) data157 := by decide +kernel
def certificate157 : CheckedProposal 2 156 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨156,158,168937981102850,167531624999757,170344337205943,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 2) data158 := by decide +kernel
def certificate158 : CheckedProposal 2 156 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨156,159,170278036369303,168872862923608,171683209814998,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 2) data159 := by decide +kernel
def certificate159 : CheckedProposal 2 156 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 156 ∧ j = 156
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate156
  ·
    by_cases h : k = 2 ∧ i = 156 ∧ j = 157
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate157
    ·
      by_cases h : k = 2 ∧ i = 156 ∧ j = 158
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate158
      ·
        by_cases h : k = 2 ∧ i = 156 ∧ j = 159
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate159
        ·
          exact none

#print axioms checked156
#print axioms checked157
#print axioms checked158
#print axioms checked159

end ABG4.R42SlopeReplayLeaves.G1024R156C09
