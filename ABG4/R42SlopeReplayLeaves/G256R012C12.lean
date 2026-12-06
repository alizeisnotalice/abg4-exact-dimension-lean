module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data195 : Proposal := ⟨12,195,98466327425308,94032473149298,102900181701318,0,0⟩
theorem checked195 : AcceptsUsing corners sharedCharacters (factor 0) data195 := by decide +kernel
def certificate195 : CheckedProposal 0 12 195 := ⟨data195,rfl,rfl,sharedCharacters,corners,checked195⟩

def data196 : Proposal := ⟨12,196,92568592901772,88183267651316,96953918152227,0,0⟩
theorem checked196 : AcceptsUsing corners sharedCharacters (factor 0) data196 := by decide +kernel
def certificate196 : CheckedProposal 0 12 196 := ⟨data196,rfl,rfl,sharedCharacters,corners,checked196⟩

def data197 : Proposal := ⟨12,197,86725569424354,82391944991972,91059193856737,0,0⟩
theorem checked197 : AcceptsUsing corners sharedCharacters (factor 0) data197 := by decide +kernel
def certificate197 : CheckedProposal 0 12 197 := ⟨data197,rfl,rfl,sharedCharacters,corners,checked197⟩

def data198 : Proposal := ⟨12,198,80940650598846,76661978176555,85219323021138,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 12 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨12,199,75217840251793,70997902308137,79437778195449,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 12 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨12,200,69562460687799,65406103953609,73718817421989,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 12 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨12,201,63981970581763,59895710685801,68068230477724,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 12 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨12,202,58486876472563,54479556325986,62494196619140,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 12 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨12,203,53091704255744,49175171600193,57008236911294,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 12 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨12,204,47815964337626,44005704855262,51626223819990,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 12 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨12,205,42684990744757,39000608954834,46369372534681,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 12 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨12,206,37730459216423,34195842406987,41265076025859,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 12 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨12,207,32990302880917,29633247883814,36347357878021,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 12 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 195
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate195
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 196
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate196
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 197
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate197
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 198
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate198
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 199
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate199
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 200
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate200
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 201
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate201
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 202
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate202
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 203
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate203
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 204
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate204
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 205
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate205
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 206
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate206
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 207
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate207
                          ·
                            exact none

#print axioms checked195
#print axioms checked196
#print axioms checked197
#print axioms checked198
#print axioms checked199
#print axioms checked200
#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R012C12
