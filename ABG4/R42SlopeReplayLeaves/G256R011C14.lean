module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R011C14

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data224 : Proposal := ⟨11,224,3509103458557,3361966742915,3656240174200,0,0⟩
theorem checked224 : AcceptsUsing corners sharedCharacters (factor 0) data224 := by decide +kernel
def certificate224 : CheckedProposal 0 11 224 := ⟨data224,rfl,rfl,sharedCharacters,corners,checked224⟩

def data225 : Proposal := ⟨11,225,3669947491618,3505797858506,3834097124729,0,0⟩
theorem checked225 : AcceptsUsing corners sharedCharacters (factor 0) data225 := by decide +kernel
def certificate225 : CheckedProposal 0 11 225 := ⟨data225,rfl,rfl,sharedCharacters,corners,checked225⟩

def data226 : Proposal := ⟨11,226,3859372133412,3688457701178,4030286565646,0,0⟩
theorem checked226 : AcceptsUsing corners sharedCharacters (factor 0) data226 := by decide +kernel
def certificate226 : CheckedProposal 0 11 226 := ⟨data226,rfl,rfl,sharedCharacters,corners,checked226⟩

def data227 : Proposal := ⟨11,227,4062084672294,3891232595935,4232936748653,0,0⟩
theorem checked227 : AcceptsUsing corners sharedCharacters (factor 0) data227 := by decide +kernel
def certificate227 : CheckedProposal 0 11 227 := ⟨data227,rfl,rfl,sharedCharacters,corners,checked227⟩

def data228 : Proposal := ⟨11,228,4265913547288,4099951176786,4431875917789,0,0⟩
theorem checked228 : AcceptsUsing corners sharedCharacters (factor 0) data228 := by decide +kernel
def certificate228 : CheckedProposal 0 11 228 := ⟨data228,rfl,rfl,sharedCharacters,corners,checked228⟩

def data229 : Proposal := ⟨11,229,4461360953431,4304109407047,4618612499815,0,0⟩
theorem checked229 : AcceptsUsing corners sharedCharacters (factor 0) data229 := by decide +kernel
def certificate229 : CheckedProposal 0 11 229 := ⟨data229,rfl,rfl,sharedCharacters,corners,checked229⟩

def data230 : Proposal := ⟨11,230,4641214358898,4496436606758,4785992111039,0,0⟩
theorem checked230 : AcceptsUsing corners sharedCharacters (factor 0) data230 := by decide +kernel
def certificate230 : CheckedProposal 0 11 230 := ⟨data230,rfl,rfl,sharedCharacters,corners,checked230⟩

def data231 : Proposal := ⟨11,231,4800215753449,4670389131715,4930042375183,0,0⟩
theorem checked231 : AcceptsUsing corners sharedCharacters (factor 0) data231 := by decide +kernel
def certificate231 : CheckedProposal 0 11 231 := ⟨data231,rfl,rfl,sharedCharacters,corners,checked231⟩

def data232 : Proposal := ⟨11,232,4934782954275,4821285918894,5048279989656,0,0⟩
theorem checked232 : AcceptsUsing corners sharedCharacters (factor 0) data232 := by decide +kernel
def certificate232 : CheckedProposal 0 11 232 := ⟨data232,rfl,rfl,sharedCharacters,corners,checked232⟩

def data233 : Proposal := ⟨11,233,5042775378832,4944492369686,5141058387979,0,0⟩
theorem checked233 : AcceptsUsing corners sharedCharacters (factor 0) data233 := by decide +kernel
def certificate233 : CheckedProposal 0 11 233 := ⟨data233,rfl,rfl,sharedCharacters,corners,checked233⟩

def data234 : Proposal := ⟨11,234,5123296203890,5039420050121,5207172357659,0,0⟩
theorem checked234 : AcceptsUsing corners sharedCharacters (factor 0) data234 := by decide +kernel
def certificate234 : CheckedProposal 0 11 234 := ⟨data234,rfl,rfl,sharedCharacters,corners,checked234⟩

def data235 : Proposal := ⟨11,235,5176523075649,5107416286695,5245629864602,0,0⟩
theorem checked235 : AcceptsUsing corners sharedCharacters (factor 0) data235 := by decide +kernel
def certificate235 : CheckedProposal 0 11 235 := ⟨data235,rfl,rfl,sharedCharacters,corners,checked235⟩

def data236 : Proposal := ⟨11,236,5203560129683,5148738453673,5258381805692,0,0⟩
theorem checked236 : AcceptsUsing corners sharedCharacters (factor 0) data236 := by decide +kernel
def certificate236 : CheckedProposal 0 11 236 := ⟨data236,rfl,rfl,sharedCharacters,corners,checked236⟩

def data237 : Proposal := ⟨11,237,5206304823965,5155394384004,5257215263927,0,0⟩
theorem checked237 : AcceptsUsing corners sharedCharacters (factor 0) data237 := by decide +kernel
def certificate237 : CheckedProposal 0 11 237 := ⟨data237,rfl,rfl,sharedCharacters,corners,checked237⟩

def data238 : Proposal := ⟨11,238,5187323901014,5123122791737,5251525010290,0,0⟩
theorem checked238 : AcceptsUsing corners sharedCharacters (factor 0) data238 := by decide +kernel
def certificate238 : CheckedProposal 0 11 238 := ⟨data238,rfl,rfl,sharedCharacters,corners,checked238⟩

def data239 : Proposal := ⟨11,239,5149733660697,5073028624260,5226438697134,0,0⟩
theorem checked239 : AcceptsUsing corners sharedCharacters (factor 0) data239 := by decide +kernel
def certificate239 : CheckedProposal 0 11 239 := ⟨data239,rfl,rfl,sharedCharacters,corners,checked239⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 11 ∧ j = 224
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate224
  ·
    by_cases h : k = 0 ∧ i = 11 ∧ j = 225
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate225
    ·
      by_cases h : k = 0 ∧ i = 11 ∧ j = 226
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate226
      ·
        by_cases h : k = 0 ∧ i = 11 ∧ j = 227
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate227
        ·
          by_cases h : k = 0 ∧ i = 11 ∧ j = 228
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate228
          ·
            by_cases h : k = 0 ∧ i = 11 ∧ j = 229
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate229
            ·
              by_cases h : k = 0 ∧ i = 11 ∧ j = 230
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate230
              ·
                by_cases h : k = 0 ∧ i = 11 ∧ j = 231
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate231
                ·
                  by_cases h : k = 0 ∧ i = 11 ∧ j = 232
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate232
                  ·
                    by_cases h : k = 0 ∧ i = 11 ∧ j = 233
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate233
                    ·
                      by_cases h : k = 0 ∧ i = 11 ∧ j = 234
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate234
                      ·
                        by_cases h : k = 0 ∧ i = 11 ∧ j = 235
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate235
                        ·
                          by_cases h : k = 0 ∧ i = 11 ∧ j = 236
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate236
                          ·
                            by_cases h : k = 0 ∧ i = 11 ∧ j = 237
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate237
                            ·
                              by_cases h : k = 0 ∧ i = 11 ∧ j = 238
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate238
                              ·
                                by_cases h : k = 0 ∧ i = 11 ∧ j = 239
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate239
                                ·
                                  exact none

#print axioms checked224
#print axioms checked225
#print axioms checked226
#print axioms checked227
#print axioms checked228
#print axioms checked229
#print axioms checked230
#print axioms checked231
#print axioms checked232
#print axioms checked233
#print axioms checked234
#print axioms checked235
#print axioms checked236
#print axioms checked237
#print axioms checked238
#print axioms checked239

end ABG4.R42SlopeReplayLeaves.G256R011C14
