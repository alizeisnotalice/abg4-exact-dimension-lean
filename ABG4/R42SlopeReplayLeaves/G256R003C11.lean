module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R003C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨3,176,233369453534027,229404532556707,237334374511347,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 3 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨3,177,228249369485666,224196312275025,232302426696306,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 3 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨3,178,223020700004403,218881255094265,227160144914542,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 3 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨3,179,217686003752797,213462367910165,221909639595429,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 3 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨3,180,212248428852795,207943293543055,216553564162535,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 3 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨3,181,206711767702240,202328362580121,211095172824358,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 3 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨3,182,201080505965420,196622636470613,205538375460228,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 3 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨3,183,195359861673622,190831937148456,199887786198789,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 3 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def data184 : Proposal := ⟨3,184,189555809611343,184962857769227,194148761453459,0,0⟩
theorem checked184 : AcceptsUsing corners sharedCharacters (factor 0) data184 := by decide +kernel
def certificate184 : CheckedProposal 0 3 184 := ⟨data184,rfl,rfl,sharedCharacters,corners,checked184⟩

def data185 : Proposal := ⟨3,185,183675085575981,179022748751234,188327422400727,0,0⟩
theorem checked185 : AcceptsUsing corners sharedCharacters (factor 0) data185 := by decide +kernel
def certificate185 : CheckedProposal 0 3 185 := ⟨data185,rfl,rfl,sharedCharacters,corners,checked185⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 3 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 3 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 3 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 3 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 3 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 3 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 3 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 3 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
                ·
                  by_cases h : k = 0 ∧ i = 3 ∧ j = 184
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate184
                  ·
                    by_cases h : k = 0 ∧ i = 3 ∧ j = 185
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate185
                    ·
                      exact none

#print axioms checked176
#print axioms checked177
#print axioms checked178
#print axioms checked179
#print axioms checked180
#print axioms checked181
#print axioms checked182
#print axioms checked183
#print axioms checked184
#print axioms checked185

end ABG4.R42SlopeReplayLeaves.G256R003C11
