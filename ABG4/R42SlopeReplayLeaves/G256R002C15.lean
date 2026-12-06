module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨2,240,5133223811846,5035746262639,5230701361053,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 2 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨2,241,5050103386614,4933768243093,5166438530134,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 2 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨2,242,4940486066322,4808726695490,5072245437155,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 2 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨2,243,4808795748911,4665470714269,4952120783553,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 2 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨2,244,4660027657685,4509196868599,4810858446770,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 2 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨2,245,4499627860666,4343609397027,4655646324304,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 2 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨2,246,4333358047373,4176144305012,4490571789735,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 2 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨2,247,4167143489418,4012624257300,4321662721537,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 2 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨2,248,4006904162656,3859639950228,4154168375084,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 2 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def data249 : Proposal := ⟨2,249,3858371480209,3722719209131,3994023751288,0,0⟩
theorem checked249 : AcceptsUsing corners sharedCharacters (factor 0) data249 := by decide +kernel
def certificate249 : CheckedProposal 0 2 249 := ⟨data249,rfl,rfl,sharedCharacters,corners,checked249⟩

def data250 : Proposal := ⟨2,250,3726895820656,3606853107870,3846938533442,0,0⟩
theorem checked250 : AcceptsUsing corners sharedCharacters (factor 0) data250 := by decide +kernel
def certificate250 : CheckedProposal 0 2 250 := ⟨data250,rfl,rfl,sharedCharacters,corners,checked250⟩

def data251 : Proposal := ⟨2,251,3617252745950,3508444455045,3726061036855,0,0⟩
theorem checked251 : AcceptsUsing corners sharedCharacters (factor 0) data251 := by decide +kernel
def certificate251 : CheckedProposal 0 2 251 := ⟨data251,rfl,rfl,sharedCharacters,corners,checked251⟩

def data252 : Proposal := ⟨2,252,3533458087949,3430018822382,3636897353517,0,0⟩
theorem checked252 : AcceptsUsing corners sharedCharacters (factor 0) data252 := by decide +kernel
def certificate252 : CheckedProposal 0 2 252 := ⟨data252,rfl,rfl,sharedCharacters,corners,checked252⟩

def data253 : Proposal := ⟨2,253,3478603487924,3381959203666,3575247772182,0,0⟩
theorem checked253 : AcceptsUsing corners sharedCharacters (factor 0) data253 := by decide +kernel
def certificate253 : CheckedProposal 0 2 253 := ⟨data253,rfl,rfl,sharedCharacters,corners,checked253⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 249
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate249
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 250
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate250
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 251
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate251
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 252
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate252
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 253
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate253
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
#print axioms checked249
#print axioms checked250
#print axioms checked251
#print axioms checked252
#print axioms checked253

end ABG4.R42SlopeReplayLeaves.G256R002C15
