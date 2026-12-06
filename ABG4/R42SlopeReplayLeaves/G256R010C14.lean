module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C14

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data224 : Proposal := ⟨10,224,3484949944960,3338722992109,3631176897810,0,0⟩
theorem checked224 : AcceptsUsing corners sharedCharacters (factor 0) data224 := by decide +kernel
def certificate224 : CheckedProposal 0 10 224 := ⟨data224,rfl,rfl,sharedCharacters,corners,checked224⟩

def data225 : Proposal := ⟨10,225,3640009716202,3473085660169,3806933772235,0,0⟩
theorem checked225 : AcceptsUsing corners sharedCharacters (factor 0) data225 := by decide +kernel
def certificate225 : CheckedProposal 0 10 225 := ⟨data225,rfl,rfl,sharedCharacters,corners,checked225⟩

def data226 : Proposal := ⟨10,226,3827957688360,3651703837021,4004211539699,0,0⟩
theorem checked226 : AcceptsUsing corners sharedCharacters (factor 0) data226 := by decide +kernel
def certificate226 : CheckedProposal 0 10 226 := ⟨data226,rfl,rfl,sharedCharacters,corners,checked226⟩

def data227 : Proposal := ⟨10,227,4032294870615,3855150057856,4209439683373,0,0⟩
theorem checked227 : AcceptsUsing corners sharedCharacters (factor 0) data227 := by decide +kernel
def certificate227 : CheckedProposal 0 10 227 := ⟨data227,rfl,rfl,sharedCharacters,corners,checked227⟩

def data228 : Proposal := ⟨10,228,4239835660484,4066738363239,4412932957729,0,0⟩
theorem checked228 : AcceptsUsing corners sharedCharacters (factor 0) data228 := by decide +kernel
def certificate228 : CheckedProposal 0 10 228 := ⟨data228,rfl,rfl,sharedCharacters,corners,checked228⟩

def data229 : Proposal := ⟨10,229,4440232970998,4275307894608,4605158047389,0,0⟩
theorem checked229 : AcceptsUsing corners sharedCharacters (factor 0) data229 := by decide +kernel
def certificate229 : CheckedProposal 0 10 229 := ⟨data229,rfl,rfl,sharedCharacters,corners,checked229⟩

def data230 : Proposal := ⟨10,230,4625564405592,4473027036782,4778101774401,0,0⟩
theorem checked230 : AcceptsUsing corners sharedCharacters (factor 0) data230 := by decide +kernel
def certificate230 : CheckedProposal 0 10 230 := ⟨data230,rfl,rfl,sharedCharacters,corners,checked230⟩

def data231 : Proposal := ⟨10,231,4789979795116,4652810025556,4927149564676,0,0⟩
theorem checked231 : AcceptsUsing corners sharedCharacters (factor 0) data231 := by decide +kernel
def certificate231 : CheckedProposal 0 10 231 := ⟨data231,rfl,rfl,sharedCharacters,corners,checked231⟩

def data232 : Proposal := ⟨10,232,4929404886285,4809397777038,5049411995532,0,0⟩
theorem checked232 : AcceptsUsing corners sharedCharacters (factor 0) data232 := by decide +kernel
def certificate232 : CheckedProposal 0 10 232 := ⟨data232,rfl,rfl,sharedCharacters,corners,checked232⟩

def data233 : Proposal := ⟨10,233,5041293514330,4939227127374,5143359901287,0,0⟩
theorem checked233 : AcceptsUsing corners sharedCharacters (factor 0) data233 := by decide +kernel
def certificate233 : CheckedProposal 0 10 233 := ⟨data233,rfl,rfl,sharedCharacters,corners,checked233⟩

def data234 : Proposal := ⟨10,234,5124419843491,5040197979017,5208641707965,0,0⟩
theorem checked234 : AcceptsUsing corners sharedCharacters (factor 0) data234 := by decide +kernel
def certificate234 : CheckedProposal 0 10 234 := ⟨data234,rfl,rfl,sharedCharacters,corners,checked234⟩

def data235 : Proposal := ⟨10,235,5178702393340,5110725781791,5246679004888,0,0⟩
theorem checked235 : AcceptsUsing corners sharedCharacters (factor 0) data235 := by decide +kernel
def certificate235 : CheckedProposal 0 10 235 := ⟨data235,rfl,rfl,sharedCharacters,corners,checked235⟩

def data236 : Proposal := ⟨10,236,5205052118548,5152046518496,5258057718601,0,0⟩
theorem checked236 : AcceptsUsing corners sharedCharacters (factor 0) data236 := by decide +kernel
def certificate236 : CheckedProposal 0 10 236 := ⟨data236,rfl,rfl,sharedCharacters,corners,checked236⟩

def data237 : Proposal := ⟨10,237,5205237530626,5152782590543,5257692470709,0,0⟩
theorem checked237 : AcceptsUsing corners sharedCharacters (factor 0) data237 := by decide +kernel
def certificate237 : CheckedProposal 0 10 237 := ⟨data237,rfl,rfl,sharedCharacters,corners,checked237⟩

def data238 : Proposal := ⟨10,238,5181760636018,5115739893086,5247781378950,0,0⟩
theorem checked238 : AcceptsUsing corners sharedCharacters (factor 0) data238 := by decide +kernel
def certificate238 : CheckedProposal 0 10 238 := ⟨data238,rfl,rfl,sharedCharacters,corners,checked238⟩

def data239 : Proposal := ⟨10,239,5137738290607,5058910478941,5216566102272,0,0⟩
theorem checked239 : AcceptsUsing corners sharedCharacters (factor 0) data239 := by decide +kernel
def certificate239 : CheckedProposal 0 10 239 := ⟨data239,rfl,rfl,sharedCharacters,corners,checked239⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 224
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate224
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 225
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate225
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 226
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate226
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 227
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate227
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 228
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate228
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 229
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate229
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 230
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate230
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 231
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate231
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 232
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate232
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 233
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate233
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 234
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate234
                      ·
                        by_cases h : k = 0 ∧ i = 10 ∧ j = 235
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate235
                        ·
                          by_cases h : k = 0 ∧ i = 10 ∧ j = 236
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate236
                          ·
                            by_cases h : k = 0 ∧ i = 10 ∧ j = 237
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate237
                            ·
                              by_cases h : k = 0 ∧ i = 10 ∧ j = 238
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate238
                              ·
                                by_cases h : k = 0 ∧ i = 10 ∧ j = 239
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

end ABG4.R42SlopeReplayLeaves.G256R010C14
