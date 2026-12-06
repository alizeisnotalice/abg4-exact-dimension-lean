module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C13

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data208 : Proposal := ⟨8,208,35036453029645,31345254560730,38727651498559,0,0⟩
theorem checked208 : AcceptsUsing corners sharedCharacters (factor 0) data208 := by decide +kernel
def certificate208 : CheckedProposal 0 8 208 := ⟨data208,rfl,rfl,sharedCharacters,corners,checked208⟩

def data209 : Proposal := ⟨8,209,30316483043613,26829587534215,33803378553012,0,0⟩
theorem checked209 : AcceptsUsing corners sharedCharacters (factor 0) data209 := by decide +kernel
def certificate209 : CheckedProposal 0 8 209 := ⟨data209,rfl,rfl,sharedCharacters,corners,checked209⟩

def data210 : Proposal := ⟨8,210,25893659871034,22648078486821,29139241255246,0,0⟩
theorem checked210 : AcceptsUsing corners sharedCharacters (factor 0) data210 := by decide +kernel
def certificate210 : CheckedProposal 0 8 210 := ⟨data210,rfl,rfl,sharedCharacters,corners,checked210⟩

def data211 : Proposal := ⟨8,211,21818903032373,18850759122308,24787046942439,0,0⟩
theorem checked211 : AcceptsUsing corners sharedCharacters (factor 0) data211 := by decide +kernel
def certificate211 : CheckedProposal 0 8 211 := ⟨data211,rfl,rfl,sharedCharacters,corners,checked211⟩

def data212 : Proposal := ⟨8,212,18139085002039,15479482509743,20798687494334,0,0⟩
theorem checked212 : AcceptsUsing corners sharedCharacters (factor 0) data212 := by decide +kernel
def certificate212 : CheckedProposal 0 8 212 := ⟨data212,rfl,rfl,sharedCharacters,corners,checked212⟩

def data213 : Proposal := ⟨8,213,14891120487187,12561835393928,17220405580446,0,0⟩
theorem checked213 : AcceptsUsing corners sharedCharacters (factor 0) data213 := by decide +kernel
def certificate213 : CheckedProposal 0 8 213 := ⟨data213,rfl,rfl,sharedCharacters,corners,checked213⟩

def data214 : Proposal := ⟨8,214,12096587699284,10106706027237,14086469371331,0,0⟩
theorem checked214 : AcceptsUsing corners sharedCharacters (factor 0) data214 := by decide +kernel
def certificate214 : CheckedProposal 0 8 214 := ⟨data214,rfl,rfl,sharedCharacters,corners,checked214⟩

def data215 : Proposal := ⟨8,215,9758409382355,8102926829581,11413891935130,0,0⟩
theorem checked215 : AcceptsUsing corners sharedCharacters (factor 0) data215 := by decide +kernel
def certificate215 : CheckedProposal 0 8 215 := ⟨data215,rfl,rfl,sharedCharacters,corners,checked215⟩

def data216 : Proposal := ⟨8,216,7860593135616,6521366227332,9199820043899,0,0⟩
theorem checked216 : AcceptsUsing corners sharedCharacters (factor 0) data216 := by decide +kernel
def certificate216 : CheckedProposal 0 8 216 := ⟨data216,rfl,rfl,sharedCharacters,corners,checked216⟩

def data217 : Proposal := ⟨8,217,6370983126522,5319603792868,7422362460176,0,0⟩
theorem checked217 : AcceptsUsing corners sharedCharacters (factor 0) data217 := by decide +kernel
def certificate217 : CheckedProposal 0 8 217 := ⟨data217,rfl,rfl,sharedCharacters,corners,checked217⟩

def data218 : Proposal := ⟨8,218,5245999814672,4447622980137,6044376649207,0,0⟩
theorem checked218 : AcceptsUsing corners sharedCharacters (factor 0) data218 := by decide +kernel
def certificate218 : CheckedProposal 0 8 218 := ⟨data218,rfl,rfl,sharedCharacters,corners,checked218⟩

def data219 : Proposal := ⟨8,219,4435950674786,3853065847736,5018835501835,0,0⟩
theorem checked219 : AcceptsUsing corners sharedCharacters (factor 0) data219 := by decide +kernel
def certificate219 : CheckedProposal 0 8 219 := ⟨data219,rfl,rfl,sharedCharacters,corners,checked219⟩

def data220 : Proposal := ⟨8,220,3889736194622,3485209918657,4294262470587,0,0⟩
theorem checked220 : AcceptsUsing corners sharedCharacters (factor 0) data220 := by decide +kernel
def certificate220 : CheckedProposal 0 8 220 := ⟨data220,rfl,rfl,sharedCharacters,corners,checked220⟩

def data221 : Proposal := ⟨8,221,3558332942932,3297475274157,3819190611708,0,0⟩
theorem checked221 : AcceptsUsing corners sharedCharacters (factor 0) data221 := by decide +kernel
def certificate221 : CheckedProposal 0 8 221 := ⟨data221,rfl,rfl,sharedCharacters,corners,checked221⟩

def data222 : Proposal := ⟨8,222,3396956274779,3248677630032,3545234919527,0,0⟩
theorem checked222 : AcceptsUsing corners sharedCharacters (factor 0) data222 := by decide +kernel
def certificate222 : CheckedProposal 0 8 222 := ⟨data222,rfl,rfl,sharedCharacters,corners,checked222⟩

def data223 : Proposal := ⟨8,223,3366117262493,3276354637662,3455879887324,0,0⟩
theorem checked223 : AcceptsUsing corners sharedCharacters (factor 0) data223 := by decide +kernel
def certificate223 : CheckedProposal 0 8 223 := ⟨data223,rfl,rfl,sharedCharacters,corners,checked223⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 208
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate208
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 209
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate209
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 210
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate210
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 211
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate211
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 212
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate212
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 213
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate213
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 214
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate214
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 215
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate215
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 216
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate216
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 217
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate217
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 218
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate218
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 219
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate219
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 220
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate220
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 221
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate221
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 222
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate222
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 223
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate223
                                ·
                                  exact none

#print axioms checked208
#print axioms checked209
#print axioms checked210
#print axioms checked211
#print axioms checked212
#print axioms checked213
#print axioms checked214
#print axioms checked215
#print axioms checked216
#print axioms checked217
#print axioms checked218
#print axioms checked219
#print axioms checked220
#print axioms checked221
#print axioms checked222
#print axioms checked223

end ABG4.R42SlopeReplayLeaves.G256R008C13
