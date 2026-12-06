module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data195 : Proposal := ⟨13,195,96162316562860,91798014166190,100526618959531,0,0⟩
theorem checked195 : AcceptsUsing corners sharedCharacters (factor 0) data195 := by decide +kernel
def certificate195 : CheckedProposal 0 13 195 := ⟨data195,rfl,rfl,sharedCharacters,corners,checked195⟩

def data196 : Proposal := ⟨13,196,90310567006653,85998612527702,94622521485604,0,0⟩
theorem checked196 : AcceptsUsing corners sharedCharacters (factor 0) data196 := by decide +kernel
def certificate196 : CheckedProposal 0 13 196 := ⟨data196,rfl,rfl,sharedCharacters,corners,checked196⟩

def data197 : Proposal := ⟨13,197,84516951658710,80260455183596,88773448133824,0,0⟩
theorem checked197 : AcceptsUsing corners sharedCharacters (factor 0) data197 := by decide +kernel
def certificate197 : CheckedProposal 0 13 197 := ⟨data197,rfl,rfl,sharedCharacters,corners,checked197⟩

def data198 : Proposal := ⟨13,198,78784855560661,74587116188899,82982594932422,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 13 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨13,199,73118464256700,68983438058575,77253490454825,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 13 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨13,200,67523498234805,63456338977329,71590657492282,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 13 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨13,201,62008046219715,58015706385806,66000386053623,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 13 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨13,202,56583476111583,52675345627143,60491606596024,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 13 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨13,203,51265381522722,47453922591840,55076840453604,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 13 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨13,204,46074484918776,42375789939989,49773179897563,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 13 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨13,205,41037361150038,37471515549268,44603206750809,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 13 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨13,206,36186769489156,32777847780933,39595691197378,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 13 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨13,207,31561304381903,28336784510536,34785824253270,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 13 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 195
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate195
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 196
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate196
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 197
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate197
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 198
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate198
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 199
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate199
          ·
            by_cases h : k = 0 ∧ i = 13 ∧ j = 200
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate200
            ·
              by_cases h : k = 0 ∧ i = 13 ∧ j = 201
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate201
              ·
                by_cases h : k = 0 ∧ i = 13 ∧ j = 202
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate202
                ·
                  by_cases h : k = 0 ∧ i = 13 ∧ j = 203
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate203
                  ·
                    by_cases h : k = 0 ∧ i = 13 ∧ j = 204
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate204
                    ·
                      by_cases h : k = 0 ∧ i = 13 ∧ j = 205
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate205
                      ·
                        by_cases h : k = 0 ∧ i = 13 ∧ j = 206
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate206
                        ·
                          by_cases h : k = 0 ∧ i = 13 ∧ j = 207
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

end ABG4.R42SlopeReplayLeaves.G256R013C12
