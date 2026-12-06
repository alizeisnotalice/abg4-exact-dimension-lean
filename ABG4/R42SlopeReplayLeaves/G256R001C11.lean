module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨1,176,238218067150655,234306720324624,242129413976686,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 1 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨1,177,233206208578919,229204915936618,237207501221219,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 1 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨1,178,228083795197591,223993929192627,232173661202555,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 1 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨1,179,222852866766684,218676204060455,227029529472913,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 1 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨1,180,217515994762111,213254762924320,221777226599902,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 1 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨1,181,212076339134124,207733262368406,216419415899843,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 1 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨1,182,206537702322534,202116043892594,210959360752474,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 1 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨1,183,200904577256833,196408175639326,205400978874339,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 1 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def data184 : Proposal := ⟨1,184,195182185274579,190615480413657,199748890135501,0,0⟩
theorem checked184 : AcceptsUsing corners sharedCharacters (factor 0) data184 := by decide +kernel
def certificate184 : CheckedProposal 0 1 184 := ⟨data184,rfl,rfl,sharedCharacters,corners,checked184⟩

def data185 : Proposal := ⟨1,185,189376499149313,184744544618781,194008453679846,0,0⟩
theorem checked185 : AcceptsUsing corners sharedCharacters (factor 0) data185 := by decide +kernel
def certificate185 : CheckedProposal 0 1 185 := ⟨data185,rfl,rfl,sharedCharacters,corners,checked185⟩

def data186 : Proposal := ⟨1,186,183494245856894,178802702369089,188185789344698,0,0⟩
theorem checked186 : AcceptsUsing corners sharedCharacters (factor 0) data186 := by decide +kernel
def certificate186 : CheckedProposal 0 1 186 := ⟨data186,rfl,rfl,sharedCharacters,corners,checked186⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 184
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate184
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 185
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate185
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 186
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate186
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
#print axioms checked186

end ABG4.R42SlopeReplayLeaves.G256R001C11
