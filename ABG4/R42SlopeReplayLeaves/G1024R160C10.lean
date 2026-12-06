module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R160C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨160,160,176921844359424,175524401255396,178319287463452,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 2) data160 := by decide +kernel
def certificate160 : CheckedProposal 2 160 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨160,161,178248717956714,176853243150459,179644192762970,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 2) data161 := by decide +kernel
def certificate161 : CheckedProposal 2 160 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨160,162,179575722931474,178182361415508,180969084447439,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 2) data162 := by decide +kernel
def certificate162 : CheckedProposal 2 160 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨160,163,180902693341470,179511588279662,182293798403278,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 160 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨160,164,182229464550091,180840757131989,183618171968194,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 2) data164 := by decide +kernel
def certificate164 : CheckedProposal 2 160 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨160,165,183555873398104,182169702703115,184942044093093,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 2) data165 := by decide +kernel
def certificate165 : CheckedProposal 2 160 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 160 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 2 ∧ i = 160 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 2 ∧ i = 160 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 2 ∧ i = 160 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 2 ∧ i = 160 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 2 ∧ i = 160 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              exact none

#print axioms checked160
#print axioms checked161
#print axioms checked162
#print axioms checked163
#print axioms checked164
#print axioms checked165

end ABG4.R42SlopeReplayLeaves.G1024R160C10
