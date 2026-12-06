module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C14

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data224 : Proposal := ⟨13,224,3545488071223,3402072119505,3688904022940,0,0⟩
theorem checked224 : AcceptsUsing corners sharedCharacters (factor 0) data224 := by decide +kernel
def certificate224 : CheckedProposal 0 13 224 := ⟨data224,rfl,rfl,sharedCharacters,corners,checked224⟩

def data225 : Proposal := ⟨13,225,3710534335907,3555217413645,3865851258168,0,0⟩
theorem checked225 : AcceptsUsing corners sharedCharacters (factor 0) data225 := by decide +kernel
def certificate225 : CheckedProposal 0 13 225 := ⟨data225,rfl,rfl,sharedCharacters,corners,checked225⟩

def data226 : Proposal := ⟨13,226,3897959748405,3738373084152,4057546412658,0,0⟩
theorem checked226 : AcceptsUsing corners sharedCharacters (factor 0) data226 := by decide +kernel
def certificate226 : CheckedProposal 0 13 226 := ⟨data226,rfl,rfl,sharedCharacters,corners,checked226⟩

def data227 : Proposal := ⟨13,227,4094502717436,3937070454146,4251934980725,0,0⟩
theorem checked227 : AcceptsUsing corners sharedCharacters (factor 0) data227 := by decide +kernel
def certificate227 : CheckedProposal 0 13 227 := ⟨data227,rfl,rfl,sharedCharacters,corners,checked227⟩

def data228 : Proposal := ⟨13,228,4289687460172,4138237223564,4441137696780,0,0⟩
theorem checked228 : AcceptsUsing corners sharedCharacters (factor 0) data228 := by decide +kernel
def certificate228 : CheckedProposal 0 13 228 := ⟨data228,rfl,rfl,sharedCharacters,corners,checked228⟩

def data229 : Proposal := ⟨13,229,4475425839719,4330698969318,4620152710120,0,0⟩
theorem checked229 : AcceptsUsing corners sharedCharacters (factor 0) data229 := by decide +kernel
def certificate229 : CheckedProposal 0 13 229 := ⟨data229,rfl,rfl,sharedCharacters,corners,checked229⟩

def data230 : Proposal := ⟨13,230,4645672270723,4508347218856,4782997322591,0,0⟩
theorem checked230 : AcceptsUsing corners sharedCharacters (factor 0) data230 := by decide +kernel
def certificate230 : CheckedProposal 0 13 230 := ⟨data230,rfl,rfl,sharedCharacters,corners,checked230⟩

def data231 : Proposal := ⟨13,231,4796128912738,4668704984423,4923552841053,0,0⟩
theorem checked231 : AcceptsUsing corners sharedCharacters (factor 0) data231 := by decide +kernel
def certificate231 : CheckedProposal 0 13 231 := ⟨data231,rfl,rfl,sharedCharacters,corners,checked231⟩

def data232 : Proposal := ⟨13,232,4923995274291,4808373076642,5039617471939,0,0⟩
theorem checked232 : AcceptsUsing corners sharedCharacters (factor 0) data232 := by decide +kernel
def certificate232 : CheckedProposal 0 13 232 := ⟨data232,rfl,rfl,sharedCharacters,corners,checked232⟩

def data233 : Proposal := ⟨13,233,5027755142611,4925302727123,5130207558099,0,0⟩
theorem checked233 : AcceptsUsing corners sharedCharacters (factor 0) data233 := by decide +kernel
def certificate233 : CheckedProposal 0 13 233 := ⟨data233,rfl,rfl,sharedCharacters,corners,checked233⟩

def data234 : Proposal := ⟨13,234,5106993592282,5018027940594,5195959243969,0,0⟩
theorem checked234 : AcceptsUsing corners sharedCharacters (factor 0) data234 := by decide +kernel
def certificate234 : CheckedProposal 0 13 234 := ⟨data234,rfl,rfl,sharedCharacters,corners,checked234⟩

def data235 : Proposal := ⟨13,235,5162237211171,5086856318439,5237618103903,0,0⟩
theorem checked235 : AcceptsUsing corners sharedCharacters (factor 0) data235 := by decide +kernel
def certificate235 : CheckedProposal 0 13 235 := ⟨data235,rfl,rfl,sharedCharacters,corners,checked235⟩

def data236 : Proposal := ⟨13,236,5194811337586,5133065101811,5256557573361,0,0⟩
theorem checked236 : AcceptsUsing corners sharedCharacters (factor 0) data236 := by decide +kernel
def certificate236 : CheckedProposal 0 13 236 := ⟨data236,rfl,rfl,sharedCharacters,corners,checked236⟩

def data237 : Proposal := ⟨13,237,5206708890618,5158328104645,5255089676591,0,0⟩
theorem checked237 : AcceptsUsing corners sharedCharacters (factor 0) data237 := by decide +kernel
def certificate237 : CheckedProposal 0 13 237 := ⟨data237,rfl,rfl,sharedCharacters,corners,checked237⟩

def data238 : Proposal := ⟨13,238,5200466240158,5143771617533,5257160862784,0,0⟩
theorem checked238 : AcceptsUsing corners sharedCharacters (factor 0) data238 := by decide +kernel
def certificate238 : CheckedProposal 0 13 238 := ⟨data238,rfl,rfl,sharedCharacters,corners,checked238⟩

def data239 : Proposal := ⟨13,239,5179042491974,5110807356950,5247277626999,0,0⟩
theorem checked239 : AcceptsUsing corners sharedCharacters (factor 0) data239 := by decide +kernel
def certificate239 : CheckedProposal 0 13 239 := ⟨data239,rfl,rfl,sharedCharacters,corners,checked239⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 224
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate224
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 225
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate225
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 226
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate226
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 227
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate227
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 228
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate228
          ·
            by_cases h : k = 0 ∧ i = 13 ∧ j = 229
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate229
            ·
              by_cases h : k = 0 ∧ i = 13 ∧ j = 230
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate230
              ·
                by_cases h : k = 0 ∧ i = 13 ∧ j = 231
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate231
                ·
                  by_cases h : k = 0 ∧ i = 13 ∧ j = 232
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate232
                  ·
                    by_cases h : k = 0 ∧ i = 13 ∧ j = 233
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate233
                    ·
                      by_cases h : k = 0 ∧ i = 13 ∧ j = 234
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate234
                      ·
                        by_cases h : k = 0 ∧ i = 13 ∧ j = 235
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate235
                        ·
                          by_cases h : k = 0 ∧ i = 13 ∧ j = 236
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate236
                          ·
                            by_cases h : k = 0 ∧ i = 13 ∧ j = 237
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate237
                            ·
                              by_cases h : k = 0 ∧ i = 13 ∧ j = 238
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate238
                              ·
                                by_cases h : k = 0 ∧ i = 13 ∧ j = 239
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

end ABG4.R42SlopeReplayLeaves.G256R013C14
