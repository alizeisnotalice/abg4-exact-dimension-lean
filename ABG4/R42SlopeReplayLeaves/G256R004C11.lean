module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨4,176,230955095290501,226964965198711,234945225382292,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 4 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨4,177,225782306524881,221705072496993,229859540552769,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 4 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨4,178,220502082058771,216339693738114,224664470379428,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 4 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨4,179,215117258196394,210872135896173,219362380496615,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 4 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨4,180,209631289647836,205306370263441,213956209032230,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 4 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨4,181,204048302595456,199647081384298,208449523806614,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 4 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨4,182,198373140157083,193899705157114,202846575157051,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 4 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨4,183,192611395785677,188070450995137,197152340576216,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 4 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def data184 : Proposal := ⟨4,184,186769429435385,182166302347815,191372556522955,0,0⟩
theorem checked184 : AcceptsUsing corners sharedCharacters (factor 0) data184 := by decide +kernel
def certificate184 : CheckedProposal 0 4 184 := ⟨data184,rfl,rfl,sharedCharacters,corners,checked184⟩

def data185 : Proposal := ⟨4,185,180854360860121,176194989675082,185513732045160,0,0⟩
theorem checked185 : AcceptsUsing corners sharedCharacters (factor 0) data185 := by decide +kernel
def certificate185 : CheckedProposal 0 4 185 := ⟨data185,rfl,rfl,sharedCharacters,corners,checked185⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 184
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate184
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 185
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

end ABG4.R42SlopeReplayLeaves.G256R004C11
