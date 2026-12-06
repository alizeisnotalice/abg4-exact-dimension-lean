module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨1,240,5157872887801,5065959369684,5249786405918,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 1 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨1,241,5085774628652,4972731864561,5198817392743,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 1 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨1,242,4985072680612,4853753968402,5116391392822,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 1 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨1,243,4859914874381,4714004811845,5005824936917,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 1 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨1,244,4715080481791,4558660757661,4871500205921,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 1 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨1,245,4555866078253,4392694878087,4719037278418,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 1 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨1,246,4387957907054,4221119340655,4554796473453,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 1 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨1,247,4217287742927,4050260986333,4384314499521,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 1 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨1,248,4049871091545,3887067921487,4212674261604,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 1 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def data249 : Proposal := ⟨1,249,3891628871640,3737650742310,4045607000970,0,0⟩
theorem checked249 : AcceptsUsing corners sharedCharacters (factor 0) data249 := by decide +kernel
def certificate249 : CheckedProposal 0 1 249 := ⟨data249,rfl,rfl,sharedCharacters,corners,checked249⟩

def data250 : Proposal := ⟨1,250,3748196413499,3607381004666,3889011822332,0,0⟩
theorem checked250 : AcceptsUsing corners sharedCharacters (factor 0) data250 := by decide +kernel
def certificate250 : CheckedProposal 0 1 250 := ⟨data250,rfl,rfl,sharedCharacters,corners,checked250⟩

def data251 : Proposal := ⟨1,251,3624726445446,3500988884220,3748464006672,0,0⟩
theorem checked251 : AcceptsUsing corners sharedCharacters (factor 0) data251 := by decide +kernel
def certificate251 : CheckedProposal 0 1 251 := ⟨data251,rfl,rfl,sharedCharacters,corners,checked251⟩

def data252 : Proposal := ⟨1,252,3525695369446,3422374874696,3629015864197,0,0⟩
theorem checked252 : AcceptsUsing corners sharedCharacters (factor 0) data252 := by decide +kernel
def certificate252 : CheckedProposal 0 1 252 := ⟨data252,rfl,rfl,sharedCharacters,corners,checked252⟩

def data253 : Proposal := ⟨1,253,3454724096562,3366048505506,3543399687618,0,0⟩
theorem checked253 : AcceptsUsing corners sharedCharacters (factor 0) data253 := by decide +kernel
def certificate253 : CheckedProposal 0 1 253 := ⟨data253,rfl,rfl,sharedCharacters,corners,checked253⟩

def data254 : Proposal := ⟨1,254,3414425562595,3333399263046,3495451862144,0,0⟩
theorem checked254 : AcceptsUsing corners sharedCharacters (factor 0) data254 := by decide +kernel
def certificate254 : CheckedProposal 0 1 254 := ⟨data254,rfl,rfl,sharedCharacters,corners,checked254⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 249
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate249
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 250
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate250
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 251
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate251
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 252
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate252
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 253
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate253
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 254
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate254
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

end ABG4.R42SlopeReplayLeaves.G256R001C15
