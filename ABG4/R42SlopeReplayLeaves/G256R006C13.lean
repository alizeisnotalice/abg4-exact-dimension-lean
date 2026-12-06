module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C13

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data208 : Proposal := ⟨6,208,39071061998294,35132567005531,43009556991057,0,0⟩
theorem checked208 : AcceptsUsing corners sharedCharacters (factor 0) data208 := by decide +kernel
def certificate208 : CheckedProposal 0 6 208 := ⟨data208,rfl,rfl,sharedCharacters,corners,checked208⟩

def data209 : Proposal := ⟨6,209,34102236526960,30341393084060,37863079969859,0,0⟩
theorem checked209 : AcceptsUsing corners sharedCharacters (factor 0) data209 := by decide +kernel
def certificate209 : CheckedProposal 0 6 209 := ⟨data209,rfl,rfl,sharedCharacters,corners,checked209⟩

def data210 : Proposal := ⟨6,210,29393608025501,25848025527074,32939190523928,0,0⟩
theorem checked210 : AcceptsUsing corners sharedCharacters (factor 0) data210 := by decide +kernel
def certificate210 : CheckedProposal 0 6 210 := ⟨data210,rfl,rfl,sharedCharacters,corners,checked210⟩

def data211 : Proposal := ⟨6,211,24997376485346,21706691196196,28288061774497,0,0⟩
theorem checked211 : AcceptsUsing corners sharedCharacters (factor 0) data211 := by decide +kernel
def certificate211 : CheckedProposal 0 6 211 := ⟨data211,rfl,rfl,sharedCharacters,corners,checked211⟩

def data212 : Proposal := ⟨6,212,20965884138595,17968103887291,23963664389898,0,0⟩
theorem checked212 : AcceptsUsing corners sharedCharacters (factor 0) data212 := by decide +kernel
def certificate212 : CheckedProposal 0 6 212 := ⟨data212,rfl,rfl,sharedCharacters,corners,checked212⟩

def data213 : Proposal := ⟨6,213,17345988710232,14672909462457,20019067958008,0,0⟩
theorem checked213 : AcceptsUsing corners sharedCharacters (factor 0) data213 := by decide +kernel
def certificate213 : CheckedProposal 0 6 213 := ⟨data213,rfl,rfl,sharedCharacters,corners,checked213⟩

def data214 : Proposal := ⟨6,214,14172827815836,11845473572522,16500182059150,0,0⟩
theorem checked214 : AcceptsUsing corners sharedCharacters (factor 0) data214 := by decide +kernel
def certificate214 : CheckedProposal 0 6 214 := ⟨data214,rfl,rfl,sharedCharacters,corners,checked214⟩

def data215 : Proposal := ⟨6,215,11464513795789,9489862110549,13439165481030,0,0⟩
theorem checked215 : AcceptsUsing corners sharedCharacters (factor 0) data215 := by decide +kernel
def certificate215 : CheckedProposal 0 6 215 := ⟨data215,rfl,rfl,sharedCharacters,corners,checked215⟩

def data216 : Proposal := ⟨6,216,9219338563002,7589344120630,10849333005373,0,0⟩
theorem checked216 : AcceptsUsing corners sharedCharacters (factor 0) data216 := by decide +kernel
def certificate216 : CheckedProposal 0 6 216 := ⟨data216,rfl,rfl,sharedCharacters,corners,checked216⟩

def data217 : Proposal := ⟨6,217,7416326334619,6109471100802,8723181568436,0,0⟩
theorem checked217 : AcceptsUsing corners sharedCharacters (factor 0) data217 := by decide +kernel
def certificate217 : CheckedProposal 0 6 217 := ⟨data217,rfl,rfl,sharedCharacters,corners,checked217⟩

def data218 : Proposal := ⟨6,218,6018791868286,5003511726192,7034072010379,0,0⟩
theorem checked218 : AcceptsUsing corners sharedCharacters (factor 0) data218 := by decide +kernel
def certificate218 : CheckedProposal 0 6 218 := ⟨data218,rfl,rfl,sharedCharacters,corners,checked218⟩

def data219 : Proposal := ⟨6,219,4979627986483,4218491770206,5740764202761,0,0⟩
theorem checked219 : AcceptsUsing corners sharedCharacters (factor 0) data219 := by decide +kernel
def certificate219 : CheckedProposal 0 6 219 := ⟨data219,rfl,rfl,sharedCharacters,corners,checked219⟩

def data220 : Proposal := ⟨6,220,4246815158931,3700417295275,4793213022587,0,0⟩
theorem checked220 : AcceptsUsing corners sharedCharacters (factor 0) data220 := by decide +kernel
def certificate220 : CheckedProposal 0 6 220 := ⟨data220,rfl,rfl,sharedCharacters,corners,checked220⟩

def data221 : Proposal := ⟨6,221,3768041558973,3397995735945,4138087382001,0,0⟩
theorem checked221 : AcceptsUsing corners sharedCharacters (factor 0) data221 := by decide +kernel
def certificate221 : CheckedProposal 0 6 221 := ⟨data221,rfl,rfl,sharedCharacters,corners,checked221⟩

def data222 : Proposal := ⟨6,222,3493946325150,3264819362065,3723073288236,0,0⟩
theorem checked222 : AcceptsUsing corners sharedCharacters (factor 0) data222 := by decide +kernel
def certificate222 : CheckedProposal 0 6 222 := ⟨data222,rfl,rfl,sharedCharacters,corners,checked222⟩

def data223 : Proposal := ⟨6,223,3380006044907,3260325693684,3499686396131,0,0⟩
theorem checked223 : AcceptsUsing corners sharedCharacters (factor 0) data223 := by decide +kernel
def certificate223 : CheckedProposal 0 6 223 := ⟨data223,rfl,rfl,sharedCharacters,corners,checked223⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 208
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate208
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 209
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate209
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 210
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate210
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 211
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate211
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 212
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate212
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 213
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate213
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 214
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate214
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 215
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate215
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 216
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate216
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 217
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate217
                    ·
                      by_cases h : k = 0 ∧ i = 6 ∧ j = 218
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate218
                      ·
                        by_cases h : k = 0 ∧ i = 6 ∧ j = 219
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate219
                        ·
                          by_cases h : k = 0 ∧ i = 6 ∧ j = 220
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate220
                          ·
                            by_cases h : k = 0 ∧ i = 6 ∧ j = 221
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate221
                            ·
                              by_cases h : k = 0 ∧ i = 6 ∧ j = 222
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate222
                              ·
                                by_cases h : k = 0 ∧ i = 6 ∧ j = 223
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

end ABG4.R42SlopeReplayLeaves.G256R006C13
