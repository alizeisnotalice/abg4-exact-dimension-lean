module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C13

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data208 : Proposal := ⟨13,208,27204035720717,24193421367676,30214650073759,0,0⟩
theorem checked208 : AcceptsUsing corners sharedCharacters (factor 0) data208 := by decide +kernel
def certificate208 : CheckedProposal 0 13 208 := ⟨data208,rfl,rfl,sharedCharacters,corners,checked208⟩

def data209 : Proposal := ⟨13,209,23159876489719,20392421002558,25927331976881,0,0⟩
theorem checked209 : AcceptsUsing corners sharedCharacters (factor 0) data209 := by decide +kernel
def certificate209 : CheckedProposal 0 13 209 := ⟨data209,rfl,rfl,sharedCharacters,corners,checked209⟩

def data210 : Proposal := ⟨13,210,19471660684929,16973324946608,21969996423250,0,0⟩
theorem checked210 : AcceptsUsing corners sharedCharacters (factor 0) data210 := by decide +kernel
def certificate210 : CheckedProposal 0 13 210 := ⟨data210,rfl,rfl,sharedCharacters,corners,checked210⟩

def data211 : Proposal := ⟨13,211,16175348308761,13965462288779,18385234328743,0,0⟩
theorem checked211 : AcceptsUsing corners sharedCharacters (factor 0) data211 := by decide +kernel
def certificate211 : CheckedProposal 0 13 211 := ⟨data211,rfl,rfl,sharedCharacters,corners,checked211⟩

def data212 : Proposal := ⟨13,212,13295267345090,11383654389917,15206880300263,0,0⟩
theorem checked212 : AcceptsUsing corners sharedCharacters (factor 0) data212 := by decide +kernel
def certificate212 : CheckedProposal 0 13 212 := ⟨data212,rfl,rfl,sharedCharacters,corners,checked212⟩

def data213 : Proposal := ⟨13,213,10840581082261,9225938667951,12455223496571,0,0⟩
theorem checked213 : AcceptsUsing corners sharedCharacters (factor 0) data213 := by decide +kernel
def certificate213 : CheckedProposal 0 13 213 := ⟨data213,rfl,rfl,sharedCharacters,corners,checked213⟩

def data214 : Proposal := ⟨13,214,8803973746559,7473977898471,10133969594646,0,0⟩
theorem checked214 : AcceptsUsing corners sharedCharacters (factor 0) data214 := by decide +kernel
def certificate214 : CheckedProposal 0 13 214 := ⟨data214,rfl,rfl,sharedCharacters,corners,checked214⟩

def data215 : Proposal := ⟨13,215,7162877551190,6095919490298,8229835612082,0,0⟩
theorem checked215 : AcceptsUsing corners sharedCharacters (factor 0) data215 := by decide +kernel
def certificate215 : CheckedProposal 0 13 215 := ⟨data215,rfl,rfl,sharedCharacters,corners,checked215⟩

def data216 : Proposal := ⟨13,216,5882751469714,5050724617750,6714778321677,0,0⟩
theorem checked216 : AcceptsUsing corners sharedCharacters (factor 0) data216 := by decide +kernel
def certificate216 : CheckedProposal 0 13 216 := ⟨data216,rfl,rfl,sharedCharacters,corners,checked216⟩

def data217 : Proposal := ⟨13,217,4921394841316,4292766181543,5550023501089,0,0⟩
theorem checked217 : AcceptsUsing corners sharedCharacters (factor 0) data217 := by decide +kernel
def certificate217 : CheckedProposal 0 13 217 := ⟨data217,rfl,rfl,sharedCharacters,corners,checked217⟩

def data218 : Proposal := ⟨13,218,4233237766779,3775772605704,4690702927854,0,0⟩
theorem checked218 : AcceptsUsing corners sharedCharacters (factor 0) data218 := by decide +kernel
def certificate218 : CheckedProposal 0 13 218 := ⟨data218,rfl,rfl,sharedCharacters,corners,checked218⟩

def data219 : Proposal := ⟨13,219,3772877010197,3455679328226,4090074692169,0,0⟩
theorem checked219 : AcceptsUsing corners sharedCharacters (factor 0) data219 := by decide +kernel
def certificate219 : CheckedProposal 0 13 219 := ⟨data219,rfl,rfl,sharedCharacters,corners,checked219⟩

def data220 : Proposal := ⟨13,220,3497557556715,3292364252894,3702750860536,0,0⟩
theorem checked220 : AcceptsUsing corners sharedCharacters (factor 0) data220 := by decide +kernel
def certificate220 : CheckedProposal 0 13 220 := ⟨data220,rfl,rfl,sharedCharacters,corners,checked220⟩

def data221 : Proposal := ⟨13,221,3368635140066,3250473517274,3486796762857,0,0⟩
theorem checked221 : AcceptsUsing corners sharedCharacters (factor 0) data221 := by decide +kernel
def certificate221 : CheckedProposal 0 13 221 := ⟨data221,rfl,rfl,sharedCharacters,corners,checked221⟩

def data222 : Proposal := ⟨13,222,3352228948469,3266641288197,3437816608742,0,0⟩
theorem checked222 : AcceptsUsing corners sharedCharacters (factor 0) data222 := by decide +kernel
def certificate222 : CheckedProposal 0 13 222 := ⟨data222,rfl,rfl,sharedCharacters,corners,checked222⟩

def data223 : Proposal := ⟨13,223,3419316040571,3298155665596,3540476415546,0,0⟩
theorem checked223 : AcceptsUsing corners sharedCharacters (factor 0) data223 := by decide +kernel
def certificate223 : CheckedProposal 0 13 223 := ⟨data223,rfl,rfl,sharedCharacters,corners,checked223⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 208
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate208
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 209
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate209
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 210
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate210
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 211
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate211
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 212
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate212
          ·
            by_cases h : k = 0 ∧ i = 13 ∧ j = 213
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate213
            ·
              by_cases h : k = 0 ∧ i = 13 ∧ j = 214
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate214
              ·
                by_cases h : k = 0 ∧ i = 13 ∧ j = 215
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate215
                ·
                  by_cases h : k = 0 ∧ i = 13 ∧ j = 216
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate216
                  ·
                    by_cases h : k = 0 ∧ i = 13 ∧ j = 217
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate217
                    ·
                      by_cases h : k = 0 ∧ i = 13 ∧ j = 218
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate218
                      ·
                        by_cases h : k = 0 ∧ i = 13 ∧ j = 219
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate219
                        ·
                          by_cases h : k = 0 ∧ i = 13 ∧ j = 220
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate220
                          ·
                            by_cases h : k = 0 ∧ i = 13 ∧ j = 221
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate221
                            ·
                              by_cases h : k = 0 ∧ i = 13 ∧ j = 222
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate222
                              ·
                                by_cases h : k = 0 ∧ i = 13 ∧ j = 223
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

end ABG4.R42SlopeReplayLeaves.G256R013C13
