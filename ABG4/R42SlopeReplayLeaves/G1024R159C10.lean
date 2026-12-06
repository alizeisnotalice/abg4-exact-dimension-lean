module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R159C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨159,160,175595269206262,174196004470200,176994533942325,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 2) data160 := by decide +kernel
def certificate160 : CheckedProposal 2 159 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨159,161,176926025242509,175528612820822,178323437664196,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 2) data161 := by decide +kernel
def certificate161 : CheckedProposal 2 159 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨159,162,178257021027931,176861608114724,179652433941139,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 2) data162 := by decide +kernel
def certificate162 : CheckedProposal 2 159 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨159,163,179588088432127,178194820492941,180981356371313,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 159 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨159,164,180919060528044,179528081144965,182310039911124,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 2) data164 := by decide +kernel
def certificate164 : CheckedProposal 2 159 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨159,165,182249771772821,180861222499534,183638321046108,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 2) data165 := by decide +kernel
def certificate165 : CheckedProposal 2 159 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 159 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 2 ∧ i = 159 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 2 ∧ i = 159 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 2 ∧ i = 159 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 2 ∧ i = 159 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 2 ∧ i = 159 ∧ j = 165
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

end ABG4.R42SlopeReplayLeaves.G1024R159C10
