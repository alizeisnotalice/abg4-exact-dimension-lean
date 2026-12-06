module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C14

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data224 : Proposal := ⟨9,224,3458599026355,3315696707114,3601501345596,0,0⟩
theorem checked224 : AcceptsUsing corners sharedCharacters (factor 0) data224 := by decide +kernel
def certificate224 : CheckedProposal 0 9 224 := ⟨data224,rfl,rfl,sharedCharacters,corners,checked224⟩

def data225 : Proposal := ⟨9,225,3604839006553,3436791136903,3772886876203,0,0⟩
theorem checked225 : AcceptsUsing corners sharedCharacters (factor 0) data225 := by decide +kernel
def certificate225 : CheckedProposal 0 9 225 := ⟨data225,rfl,rfl,sharedCharacters,corners,checked225⟩

def data226 : Proposal := ⟨9,226,3789200202784,3608624640034,3969775765534,0,0⟩
theorem checked226 : AcceptsUsing corners sharedCharacters (factor 0) data226 := by decide +kernel
def certificate226 : CheckedProposal 0 9 226 := ⟨data226,rfl,rfl,sharedCharacters,corners,checked226⟩

def data227 : Proposal := ⟨9,227,3993836587728,3810648331708,4177024843749,0,0⟩
theorem checked227 : AcceptsUsing corners sharedCharacters (factor 0) data227 := by decide +kernel
def certificate227 : CheckedProposal 0 9 227 := ⟨data227,rfl,rfl,sharedCharacters,corners,checked227⟩

def data228 : Proposal := ⟨9,228,4204425785783,4024418978735,4384432592831,0,0⟩
theorem checked228 : AcceptsUsing corners sharedCharacters (factor 0) data228 := by decide +kernel
def certificate228 : CheckedProposal 0 9 228 := ⟨data228,rfl,rfl,sharedCharacters,corners,checked228⟩

def data229 : Proposal := ⟨9,229,4409665284195,4237049455699,4582281112691,0,0⟩
theorem checked229 : AcceptsUsing corners sharedCharacters (factor 0) data229 := by decide +kernel
def certificate229 : CheckedProposal 0 9 229 := ⟨data229,rfl,rfl,sharedCharacters,corners,checked229⟩

def data230 : Proposal := ⟨9,230,4600830865172,4440206042856,4761455687488,0,0⟩
theorem checked230 : AcceptsUsing corners sharedCharacters (factor 0) data230 := by decide +kernel
def certificate230 : CheckedProposal 0 9 230 := ⟨data230,rfl,rfl,sharedCharacters,corners,checked230⟩

def data231 : Proposal := ⟨9,231,4771399738058,4626318376061,4916481100055,0,0⟩
theorem checked231 : AcceptsUsing corners sharedCharacters (factor 0) data231 := by decide +kernel
def certificate231 : CheckedProposal 0 9 231 := ⟨data231,rfl,rfl,sharedCharacters,corners,checked231⟩

def data232 : Proposal := ⟨9,232,4916733981363,4789471903434,5043996059292,0,0⟩
theorem checked232 : AcceptsUsing corners sharedCharacters (factor 0) data232 := by decide +kernel
def certificate232 : CheckedProposal 0 9 232 := ⟨data232,rfl,rfl,sharedCharacters,corners,checked232⟩

def data233 : Proposal := ⟨9,233,5033816727706,4925552156196,5142081299215,0,0⟩
theorem checked233 : AcceptsUsing corners sharedCharacters (factor 0) data233 := by decide +kernel
def certificate233 : CheckedProposal 0 9 233 := ⟨data233,rfl,rfl,sharedCharacters,corners,checked233⟩

def data234 : Proposal := ⟨9,234,5121032421395,5031996724281,5210068118509,0,0⟩
theorem checked234 : AcceptsUsing corners sharedCharacters (factor 0) data234 := by decide +kernel
def certificate234 : CheckedProposal 0 9 234 := ⟨data234,rfl,rfl,sharedCharacters,corners,checked234⟩

def data235 : Proposal := ⟨9,235,5177982457170,5107589065566,5248375848773,0,0⟩
theorem checked235 : AcceptsUsing corners sharedCharacters (factor 0) data235 := by decide +kernel
def certificate235 : CheckedProposal 0 9 235 := ⟨data235,rfl,rfl,sharedCharacters,corners,checked235⟩

def data236 : Proposal := ⟨9,236,5205327998500,5152285422828,5258370574171,0,0⟩
theorem checked236 : AcceptsUsing corners sharedCharacters (factor 0) data236 := by decide +kernel
def certificate236 : CheckedProposal 0 9 236 := ⟨data236,rfl,rfl,sharedCharacters,corners,checked236⟩

def data237 : Proposal := ⟨9,237,5204652470366,5151830475720,5257474465013,0,0⟩
theorem checked237 : AcceptsUsing corners sharedCharacters (factor 0) data237 := by decide +kernel
def certificate237 : CheckedProposal 0 9 237 := ⟨data237,rfl,rfl,sharedCharacters,corners,checked237⟩

def data238 : Proposal := ⟨9,238,5178336984722,5111818838273,5244855131171,0,0⟩
theorem checked238 : AcceptsUsing corners sharedCharacters (factor 0) data238 := by decide +kernel
def certificate238 : CheckedProposal 0 9 238 := ⟨data238,rfl,rfl,sharedCharacters,corners,checked238⟩

def data239 : Proposal := ⟨9,239,5129442745367,5049926166746,5208959323987,0,0⟩
theorem checked239 : AcceptsUsing corners sharedCharacters (factor 0) data239 := by decide +kernel
def certificate239 : CheckedProposal 0 9 239 := ⟨data239,rfl,rfl,sharedCharacters,corners,checked239⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 224
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate224
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 225
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate225
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 226
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate226
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 227
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate227
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 228
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate228
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 229
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate229
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 230
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate230
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 231
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate231
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 232
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate232
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 233
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate233
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 234
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate234
                      ·
                        by_cases h : k = 0 ∧ i = 9 ∧ j = 235
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate235
                        ·
                          by_cases h : k = 0 ∧ i = 9 ∧ j = 236
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate236
                          ·
                            by_cases h : k = 0 ∧ i = 9 ∧ j = 237
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate237
                            ·
                              by_cases h : k = 0 ∧ i = 9 ∧ j = 238
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate238
                              ·
                                by_cases h : k = 0 ∧ i = 9 ∧ j = 239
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

end ABG4.R42SlopeReplayLeaves.G256R009C14
