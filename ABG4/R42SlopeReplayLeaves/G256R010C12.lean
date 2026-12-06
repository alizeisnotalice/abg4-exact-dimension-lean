module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data197 : Proposal := ⟨10,197,91423220473858,86950649733051,95895791214665,0,0⟩
theorem checked197 : AcceptsUsing corners sharedCharacters (factor 0) data197 := by decide +kernel
def certificate197 : CheckedProposal 0 10 197 := ⟨data197,rfl,rfl,sharedCharacters,corners,checked197⟩

def data198 : Proposal := ⟨10,198,85544272238635,81119172486613,89969371990657,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 10 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨10,199,79720421322776,75346225849006,84094616796547,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 10 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨10,200,73956260374446,69637160859800,78275359889093,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 10 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨10,201,68258008299622,63999542904645,72516473694599,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 10 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨10,202,62634389935606,58444111766674,66824668104538,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 10 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨10,203,57097615610599,52985820734494,61209410486704,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 10 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨10,204,51664418893569,47644890811192,55683946975946,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 10 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨10,205,46357068719171,42447758309009,50266379129332,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 10 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨10,206,41204205292156,37427708992174,44980701592138,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 10 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨10,207,36241258473202,32624887973851,39857628972552,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 10 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 197
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate197
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 198
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate198
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 199
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate199
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 200
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate200
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 201
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate201
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 202
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate202
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 203
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate203
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 204
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate204
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 205
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate205
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 206
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate206
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 207
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate207
                      ·
                        exact none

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

end ABG4.R42SlopeReplayLeaves.G256R010C12
