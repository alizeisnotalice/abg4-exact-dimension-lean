module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C13

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data208 : Proposal := ⟨2,208,48538014086440,44188880191846,52887147981035,0,0⟩
theorem checked208 : AcceptsUsing corners sharedCharacters (factor 0) data208 := by decide +kernel
def certificate208 : CheckedProposal 0 2 208 := ⟨data208,rfl,rfl,sharedCharacters,corners,checked208⟩

def data209 : Proposal := ⟨2,209,43163844564710,38933914833939,47393774295481,0,0⟩
theorem checked209 : AcceptsUsing corners sharedCharacters (factor 0) data209 := by decide +kernel
def certificate209 : CheckedProposal 0 2 209 := ⟨data209,rfl,rfl,sharedCharacters,corners,checked209⟩

def data210 : Proposal := ⟨2,210,37970146391988,33890798771602,42049494012374,0,0⟩
theorem checked210 : AcceptsUsing corners sharedCharacters (factor 0) data210 := by decide +kernel
def certificate210 : CheckedProposal 0 2 210 := ⟨data210,rfl,rfl,sharedCharacters,corners,checked210⟩

def data211 : Proposal := ⟨2,211,33001680833094,29110286194233,36893075471955,0,0⟩
theorem checked211 : AcceptsUsing corners sharedCharacters (factor 0) data211 := by decide +kernel
def certificate211 : CheckedProposal 0 2 211 := ⟨data211,rfl,rfl,sharedCharacters,corners,checked211⟩

def data212 : Proposal := ⟨2,212,28309719042787,24648235334767,31971202750807,0,0⟩
theorem checked212 : AcceptsUsing corners sharedCharacters (factor 0) data212 := by decide +kernel
def certificate212 : CheckedProposal 0 2 212 := ⟨data212,rfl,rfl,sharedCharacters,corners,checked212⟩

def data213 : Proposal := ⟨2,213,23949166023441,20561268080478,27337063966403,0,0⟩
theorem checked213 : AcceptsUsing corners sharedCharacters (factor 0) data213 := by decide +kernel
def certificate213 : CheckedProposal 0 2 213 := ⟨data213,rfl,rfl,sharedCharacters,corners,checked213⟩

def data214 : Proposal := ⟨2,214,19973791739340,16900534689007,23047048789673,0,0⟩
theorem checked214 : AcceptsUsing corners sharedCharacters (factor 0) data214 := by decide +kernel
def certificate214 : CheckedProposal 0 2 214 := ⟨data214,rfl,rfl,sharedCharacters,corners,checked214⟩

def data215 : Proposal := ⟨2,215,16429971484213,13704570008280,19155372960146,0,0⟩
theorem checked215 : AcceptsUsing corners sharedCharacters (factor 0) data215 := by decide +kernel
def certificate215 : CheckedProposal 0 2 215 := ⟨data215,rfl,rfl,sharedCharacters,corners,checked215⟩

def data216 : Proposal := ⟨2,216,13350138408587,10993064383673,15707212433501,0,0⟩
theorem checked216 : AcceptsUsing corners sharedCharacters (factor 0) data216 := by decide +kernel
def certificate216 : CheckedProposal 0 2 216 := ⟨data216,rfl,rfl,sharedCharacters,corners,checked216⟩

def data217 : Proposal := ⟨2,217,10747710942437,8763548155451,12731873729422,0,0⟩
theorem checked217 : AcceptsUsing corners sharedCharacters (factor 0) data217 := by decide +kernel
def certificate217 : CheckedProposal 0 2 217 := ⟨data217,rfl,rfl,sharedCharacters,corners,checked217⟩

def data218 : Proposal := ⟨2,218,8615076077112,6992112788443,10238039365781,0,0⟩
theorem checked218 : AcceptsUsing corners sharedCharacters (factor 0) data218 := by decide +kernel
def certificate218 : CheckedProposal 0 2 218 := ⟨data218,rfl,rfl,sharedCharacters,corners,checked218⟩

def data219 : Proposal := ⟨2,219,6925198199928,5637750170424,8212646229433,0,0⟩
theorem checked219 : AcceptsUsing corners sharedCharacters (factor 0) data219 := by decide +kernel
def certificate219 : CheckedProposal 0 2 219 := ⟨data219,rfl,rfl,sharedCharacters,corners,checked219⟩

def data220 : Proposal := ⟨2,220,5636125308447,4648651108938,6623599507957,0,0⟩
theorem checked220 : AcceptsUsing corners sharedCharacters (factor 0) data220 := by decide +kernel
def certificate220 : CheckedProposal 0 2 220 := ⟨data220,rfl,rfl,sharedCharacters,corners,checked220⟩

def data221 : Proposal := ⟨2,221,4696840978556,3968548161495,5425133795617,0,0⟩
theorem checked221 : AcceptsUsing corners sharedCharacters (factor 0) data221 := by decide +kernel
def certificate221 : CheckedProposal 0 2 221 := ⟨data221,rfl,rfl,sharedCharacters,corners,checked221⟩

def data222 : Proposal := ⟨2,222,4052903476211,3541789041438,4564017910984,0,0⟩
theorem checked222 : AcceptsUsing corners sharedCharacters (factor 0) data222 := by decide +kernel
def certificate222 : CheckedProposal 0 2 222 := ⟨data222,rfl,rfl,sharedCharacters,corners,checked222⟩

def data223 : Proposal := ⟨2,223,3650880987111,3316676995783,3985084978440,0,0⟩
theorem checked223 : AcceptsUsing corners sharedCharacters (factor 0) data223 := by decide +kernel
def certificate223 : CheckedProposal 0 2 223 := ⟨data223,rfl,rfl,sharedCharacters,corners,checked223⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 208
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate208
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 209
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate209
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 210
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate210
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 211
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate211
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 212
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate212
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 213
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate213
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 214
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate214
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 215
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate215
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 216
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate216
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 217
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate217
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 218
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate218
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 219
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate219
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 220
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate220
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 221
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate221
                            ·
                              by_cases h : k = 0 ∧ i = 2 ∧ j = 222
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate222
                              ·
                                by_cases h : k = 0 ∧ i = 2 ∧ j = 223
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

end ABG4.R42SlopeReplayLeaves.G256R002C13
