module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R005C13

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data208 : Proposal := ⟨5,208,41270342826311,37217801571112,45322884081509,0,0⟩
theorem checked208 : AcceptsUsing corners sharedCharacters (factor 0) data208 := by decide +kernel
def certificate208 : CheckedProposal 0 5 208 := ⟨data208,rfl,rfl,sharedCharacters,corners,checked208⟩

def data209 : Proposal := ⟨5,209,36187361320191,32297954416050,40076768224332,0,0⟩
theorem checked209 : AcceptsUsing corners sharedCharacters (factor 0) data209 := by decide +kernel
def certificate209 : CheckedProposal 0 5 209 := ⟨data209,rfl,rfl,sharedCharacters,corners,checked209⟩

def data210 : Proposal := ⟨5,210,31344678466636,27655309989373,35034046943899,0,0⟩
theorem checked210 : AcceptsUsing corners sharedCharacters (factor 0) data210 := by decide +kernel
def certificate210 : CheckedProposal 0 5 210 := ⟨data210,rfl,rfl,sharedCharacters,corners,checked210⟩

def data211 : Proposal := ⟨5,211,26793809305102,23344719956156,30242898654048,0,0⟩
theorem checked211 : AcceptsUsing corners sharedCharacters (factor 0) data211 := by decide +kernel
def certificate211 : CheckedProposal 0 5 211 := ⟨data211,rfl,rfl,sharedCharacters,corners,checked211⟩

def data212 : Proposal := ⟨5,212,22588387403469,19419954231594,25756820575344,0,0⟩
theorem checked212 : AcceptsUsing corners sharedCharacters (factor 0) data212 := by decide +kernel
def certificate212 : CheckedProposal 0 5 212 := ⟨data212,rfl,rfl,sharedCharacters,corners,checked212⟩

def data213 : Proposal := ⟨5,213,18779012266438,15927334491798,21630690041077,0,0⟩
theorem checked213 : AcceptsUsing corners sharedCharacters (factor 0) data213 := by decide +kernel
def certificate213 : CheckedProposal 0 5 213 := ⟨data213,rfl,rfl,sharedCharacters,corners,checked213⟩

def data214 : Proposal := ⟨5,214,15406981119988,12899003492674,17914958747302,0,0⟩
theorem checked214 : AcceptsUsing corners sharedCharacters (factor 0) data214 := by decide +kernel
def certificate214 : CheckedProposal 0 5 214 := ⟨data214,rfl,rfl,sharedCharacters,corners,checked214⟩

def data215 : Proposal := ⟨5,215,12498271269534,10347679520055,14648863019013,0,0⟩
theorem checked215 : AcceptsUsing corners sharedCharacters (factor 0) data215 := by decide +kernel
def certificate215 : CheckedProposal 0 5 215 := ⟨data215,rfl,rfl,sharedCharacters,corners,checked215⟩

def data216 : Proposal := ⟨5,216,10059476847421,8264608983707,11854344711136,0,0⟩
theorem checked216 : AcceptsUsing corners sharedCharacters (factor 0) data216 := by decide +kernel
def certificate216 : CheckedProposal 0 5 216 := ⟨data216,rfl,rfl,sharedCharacters,corners,checked216⟩

def data217 : Proposal := ⟨5,217,8076961046653,6621356380899,9532565712407,0,0⟩
theorem checked217 : AcceptsUsing corners sharedCharacters (factor 0) data217 := by decide +kernel
def certificate217 : CheckedProposal 0 5 217 := ⟨data217,rfl,rfl,sharedCharacters,corners,checked217⟩

def data218 : Proposal := ⟨5,218,6519373393787,5374633284612,7664113502962,0,0⟩
theorem checked218 : AcceptsUsing corners sharedCharacters (factor 0) data218 := by decide +kernel
def certificate218 : CheckedProposal 0 5 218 := ⟨data218,rfl,rfl,sharedCharacters,corners,checked218⟩

def data219 : Proposal := ⟨5,219,5342532547711,4472453993561,6212611101861,0,0⟩
theorem checked219 : AcceptsUsing corners sharedCharacters (factor 0) data219 := by decide +kernel
def certificate219 : CheckedProposal 0 5 219 := ⟨data219,rfl,rfl,sharedCharacters,corners,checked219⟩

def data220 : Proposal := ⟨5,220,4495125948690,3859932228739,5130319668641,0,0⟩
theorem checked220 : AcceptsUsing corners sharedCharacters (factor 0) data220 := by decide +kernel
def certificate220 : CheckedProposal 0 5 220 := ⟨data220,rfl,rfl,sharedCharacters,corners,checked220⟩

def data221 : Proposal := ⟨5,221,3923870399698,3483705780663,4364035018733,0,0⟩
theorem checked221 : AcceptsUsing corners sharedCharacters (factor 0) data221 := by decide +kernel
def certificate221 : CheckedProposal 0 5 221 := ⟨data221,rfl,rfl,sharedCharacters,corners,checked221⟩

def data222 : Proposal := ⟨5,222,3577382170341,3294730953001,3860033387681,0,0⟩
theorem checked222 : AcceptsUsing corners sharedCharacters (factor 0) data222 := by decide +kernel
def certificate222 : CheckedProposal 0 5 222 := ⟨data222,rfl,rfl,sharedCharacters,corners,checked222⟩

def data223 : Proposal := ⟨5,223,3408603848486,3249675756902,3567531940069,0,0⟩
theorem checked223 : AcceptsUsing corners sharedCharacters (factor 0) data223 := by decide +kernel
def certificate223 : CheckedProposal 0 5 223 := ⟨data223,rfl,rfl,sharedCharacters,corners,checked223⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 5 ∧ j = 208
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate208
  ·
    by_cases h : k = 0 ∧ i = 5 ∧ j = 209
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate209
    ·
      by_cases h : k = 0 ∧ i = 5 ∧ j = 210
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate210
      ·
        by_cases h : k = 0 ∧ i = 5 ∧ j = 211
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate211
        ·
          by_cases h : k = 0 ∧ i = 5 ∧ j = 212
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate212
          ·
            by_cases h : k = 0 ∧ i = 5 ∧ j = 213
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate213
            ·
              by_cases h : k = 0 ∧ i = 5 ∧ j = 214
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate214
              ·
                by_cases h : k = 0 ∧ i = 5 ∧ j = 215
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate215
                ·
                  by_cases h : k = 0 ∧ i = 5 ∧ j = 216
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate216
                  ·
                    by_cases h : k = 0 ∧ i = 5 ∧ j = 217
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate217
                    ·
                      by_cases h : k = 0 ∧ i = 5 ∧ j = 218
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate218
                      ·
                        by_cases h : k = 0 ∧ i = 5 ∧ j = 219
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate219
                        ·
                          by_cases h : k = 0 ∧ i = 5 ∧ j = 220
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate220
                          ·
                            by_cases h : k = 0 ∧ i = 5 ∧ j = 221
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate221
                            ·
                              by_cases h : k = 0 ∧ i = 5 ∧ j = 222
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate222
                              ·
                                by_cases h : k = 0 ∧ i = 5 ∧ j = 223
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

end ABG4.R42SlopeReplayLeaves.G256R005C13
