module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨9,240,5061595308950,4970042596367,5153148021532,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 9 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨9,241,4978866496231,4876477327999,5081255664464,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 9 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨9,242,4885650807774,4773397121474,4997904494073,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 9 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨9,243,4786534446674,4665667137645,4907401755704,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 9 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨9,244,4686156505964,4558011216424,4814301795505,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 9 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨9,245,4589063512964,4455404872886,4722722153042,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 9 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨9,246,4499560252386,4362410546891,4636709957881,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 9 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                exact none

#print axioms checked240
#print axioms checked241
#print axioms checked242
#print axioms checked243
#print axioms checked244
#print axioms checked245
#print axioms checked246

end ABG4.R42SlopeReplayLeaves.G256R009C15
