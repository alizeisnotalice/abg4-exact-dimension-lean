module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C14

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data224 : Proposal := ⟨6,224,3387349390042,3273581287511,3501117492573,0,0⟩
theorem checked224 : AcceptsUsing corners sharedCharacters (factor 0) data224 := by decide +kernel
def certificate224 : CheckedProposal 0 6 224 := ⟨data224,rfl,rfl,sharedCharacters,corners,checked224⟩

def data225 : Proposal := ⟨6,225,3482847733599,3325562257152,3640133210046,0,0⟩
theorem checked225 : AcceptsUsing corners sharedCharacters (factor 0) data225 := by decide +kernel
def certificate225 : CheckedProposal 0 6 225 := ⟨data225,rfl,rfl,sharedCharacters,corners,checked225⟩

def data226 : Proposal := ⟨6,226,3638782439118,3454978149992,3822586728244,0,0⟩
theorem checked226 : AcceptsUsing corners sharedCharacters (factor 0) data226 := by decide +kernel
def certificate226 : CheckedProposal 0 6 226 := ⟨data226,rfl,rfl,sharedCharacters,corners,checked226⟩

def data227 : Proposal := ⟨6,227,3832306704503,3635422085749,4029191323257,0,0⟩
theorem checked227 : AcceptsUsing corners sharedCharacters (factor 0) data227 := by decide +kernel
def certificate227 : CheckedProposal 0 6 227 := ⟨data227,rfl,rfl,sharedCharacters,corners,checked227⟩

def data228 : Proposal := ⟨6,228,4044841507470,3845835615417,4243847399523,0,0⟩
theorem checked228 : AcceptsUsing corners sharedCharacters (factor 0) data228 := by decide +kernel
def certificate228 : CheckedProposal 0 6 228 := ⟨data228,rfl,rfl,sharedCharacters,corners,checked228⟩

def data229 : Proposal := ⟨6,229,4261485648987,4067233477813,4455737820161,0,0⟩
theorem checked229 : AcceptsUsing corners sharedCharacters (factor 0) data229 := by decide +kernel
def certificate229 : CheckedProposal 0 6 229 := ⟨data229,rfl,rfl,sharedCharacters,corners,checked229⟩

def data230 : Proposal := ⟨6,230,4470479946948,4284651310057,4656308583840,0,0⟩
theorem checked230 : AcceptsUsing corners sharedCharacters (factor 0) data230 := by decide +kernel
def certificate230 : CheckedProposal 0 6 230 := ⟨data230,rfl,rfl,sharedCharacters,corners,checked230⟩

def data231 : Proposal := ⟨6,231,4662741159730,4490893528532,4834588790929,0,0⟩
theorem checked231 : AcceptsUsing corners sharedCharacters (factor 0) data231 := by decide +kernel
def certificate231 : CheckedProposal 0 6 231 := ⟨data231,rfl,rfl,sharedCharacters,corners,checked231⟩

def data232 : Proposal := ⟨6,232,4831467396154,4677737362790,4985197429518,0,0⟩
theorem checked232 : AcceptsUsing corners sharedCharacters (factor 0) data232 := by decide +kernel
def certificate232 : CheckedProposal 0 6 232 := ⟨data232,rfl,rfl,sharedCharacters,corners,checked232⟩

def data233 : Proposal := ⟨6,233,4971809657408,4838959628248,5104659686567,0,0⟩
theorem checked233 : AcceptsUsing corners sharedCharacters (factor 0) data233 := by decide +kernel
def certificate233 : CheckedProposal 0 6 233 := ⟨data233,rfl,rfl,sharedCharacters,corners,checked233⟩

def data234 : Proposal := ⟨6,234,5080600991165,4970205793535,5190996188795,0,0⟩
theorem checked234 : AcceptsUsing corners sharedCharacters (factor 0) data234 := by decide +kernel
def certificate234 : CheckedProposal 0 6 234 := ⟨data234,rfl,rfl,sharedCharacters,corners,checked234⟩

def data235 : Proposal := ⟨6,235,5156133737805,5068735140444,5243532335166,0,0⟩
theorem checked235 : AcceptsUsing corners sharedCharacters (factor 0) data235 := by decide +kernel
def certificate235 : CheckedProposal 0 6 235 := ⟨data235,rfl,rfl,sharedCharacters,corners,checked235⟩

def data236 : Proposal := ⟨6,236,5197975437881,5133211641749,5262739234013,0,0⟩
theorem checked236 : AcceptsUsing corners sharedCharacters (factor 0) data236 := by decide +kernel
def certificate236 : CheckedProposal 0 6 236 := ⟨data236,rfl,rfl,sharedCharacters,corners,checked236⟩

def data237 : Proposal := ⟨6,237,5206814537086,5155056315919,5258572758252,0,0⟩
theorem checked237 : AcceptsUsing corners sharedCharacters (factor 0) data237 := by decide +kernel
def certificate237 : CheckedProposal 0 6 237 := ⟨data237,rfl,rfl,sharedCharacters,corners,checked237⟩

def data238 : Proposal := ⟨6,238,5184327748501,5115329356456,5253326140546,0,0⟩
theorem checked238 : AcceptsUsing corners sharedCharacters (factor 0) data238 := by decide +kernel
def certificate238 : CheckedProposal 0 6 238 := ⟨data238,rfl,rfl,sharedCharacters,corners,checked238⟩

def data239 : Proposal := ⟨6,239,5133061667551,5049443798862,5216679536240,0,0⟩
theorem checked239 : AcceptsUsing corners sharedCharacters (factor 0) data239 := by decide +kernel
def certificate239 : CheckedProposal 0 6 239 := ⟨data239,rfl,rfl,sharedCharacters,corners,checked239⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 224
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate224
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 225
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate225
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 226
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate226
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 227
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate227
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 228
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate228
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 229
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate229
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 230
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate230
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 231
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate231
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 232
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate232
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 233
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate233
                    ·
                      by_cases h : k = 0 ∧ i = 6 ∧ j = 234
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate234
                      ·
                        by_cases h : k = 0 ∧ i = 6 ∧ j = 235
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate235
                        ·
                          by_cases h : k = 0 ∧ i = 6 ∧ j = 236
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate236
                          ·
                            by_cases h : k = 0 ∧ i = 6 ∧ j = 237
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate237
                            ·
                              by_cases h : k = 0 ∧ i = 6 ∧ j = 238
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate238
                              ·
                                by_cases h : k = 0 ∧ i = 6 ∧ j = 239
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

end ABG4.R42SlopeReplayLeaves.G256R006C14
