module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨0,240,5179961417358,5096492224483,5263430610233,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 0 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨0,241,5121684594382,5014648935665,5228720253099,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 0 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨0,242,5032915655212,4905254435523,5160576874901,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 0 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨0,243,4917471596704,4772260464316,5062682729092,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 0 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨0,244,4779856261746,4621003755379,4938708768112,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 0 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨0,245,4625151603772,4456932668504,4793370539040,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 0 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨0,246,4458897308227,4284780910650,4633013705804,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 0 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨0,247,4286954983482,4110589459992,4463320506972,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 0 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨0,248,4115354742146,3939941491792,4290767992501,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 0 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def data249 : Proposal := ⟨0,249,3950124086425,3780423727298,4119824445551,0,0⟩
theorem checked249 : AcceptsUsing corners sharedCharacters (factor 0) data249 := by decide +kernel
def certificate249 : CheckedProposal 0 0 249 := ⟨data249,rfl,rfl,sharedCharacters,corners,checked249⟩

def data250 : Proposal := ⟨0,250,3797101553125,3637709192134,3956493914116,0,0⟩
theorem checked250 : AcceptsUsing corners sharedCharacters (factor 0) data250 := by decide +kernel
def certificate250 : CheckedProposal 0 0 250 := ⟨data250,rfl,rfl,sharedCharacters,corners,checked250⟩

def data251 : Proposal := ⟨0,251,3661740406172,3516925781299,3806555031045,0,0⟩
theorem checked251 : AcceptsUsing corners sharedCharacters (factor 0) data251 := by decide +kernel
def certificate251 : CheckedProposal 0 0 251 := ⟨data251,rfl,rfl,sharedCharacters,corners,checked251⟩

def data252 : Proposal := ⟨0,252,3548910489131,3422458364839,3675362613422,0,0⟩
theorem checked252 : AcceptsUsing corners sharedCharacters (factor 0) data252 := by decide +kernel
def certificate252 : CheckedProposal 0 0 252 := ⟨data252,rfl,rfl,sharedCharacters,corners,checked252⟩

def data253 : Proposal := ⟨0,253,3462708747677,3357768492573,3567649002780,0,0⟩
theorem checked253 : AcceptsUsing corners sharedCharacters (factor 0) data253 := by decide +kernel
def certificate253 : CheckedProposal 0 0 253 := ⟨data253,rfl,rfl,sharedCharacters,corners,checked253⟩

def data254 : Proposal := ⟨0,254,3406290424896,3325244606658,3487336243134,0,0⟩
theorem checked254 : AcceptsUsing corners sharedCharacters (factor 0) data254 := by decide +kernel
def certificate254 : CheckedProposal 0 0 254 := ⟨data254,rfl,rfl,sharedCharacters,corners,checked254⟩

def data255 : Proposal := ⟨0,255,3381733091686,3317459598784,3446006584587,0,0⟩
theorem checked255 : AcceptsUsing corners sharedCharacters (factor 0) data255 := by decide +kernel
def certificate255 : CheckedProposal 0 0 255 := ⟨data255,rfl,rfl,sharedCharacters,corners,checked255⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 249
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate249
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 250
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate250
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 251
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate251
                        ·
                          by_cases h : k = 0 ∧ i = 0 ∧ j = 252
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate252
                          ·
                            by_cases h : k = 0 ∧ i = 0 ∧ j = 253
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate253
                            ·
                              by_cases h : k = 0 ∧ i = 0 ∧ j = 254
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate254
                              ·
                                by_cases h : k = 0 ∧ i = 0 ∧ j = 255
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate255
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
#print axioms checked254
#print axioms checked255

end ABG4.R42SlopeReplayLeaves.G256R000C15
