module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨7,240,5050942387599,4959898644834,5141986130364,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 7 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨7,241,4955688059644,4855437254770,5055938864517,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 7 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨7,242,4845736617501,4735455725054,4956017509948,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 7 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨7,243,4725952655939,4606421780595,4845483531282,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 7 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨7,244,4601406761595,4474242373190,4728571149999,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 7 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨7,245,4477228652651,4343664228089,4610793077213,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 7 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨7,246,4358450456982,4220467042141,4496433871823,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 7 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨7,247,4249843424275,4109496877891,4390189970659,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 7 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨7,248,4155753405297,4015116786062,4296390024532,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 7 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 7 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    exact none

#print axioms checked240
#print axioms checked241
#print axioms checked242
#print axioms checked243
#print axioms checked244
#print axioms checked245
#print axioms checked246
#print axioms checked247
#print axioms checked248

end ABG4.R42SlopeReplayLeaves.G256R007C15
