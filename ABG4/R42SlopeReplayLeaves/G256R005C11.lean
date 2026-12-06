module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R005C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨5,176,228548994829636,224534834183030,232563155476242,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 5 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨5,177,223324522931248,219224384608685,227424661253812,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 5 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨5,178,217993881476712,213809925577497,222177837375927,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 5 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨5,179,212560196923040,208295076892792,216825316953288,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 5 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨5,180,207027242998384,202684150660937,211370335335830,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 5 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨5,181,201399491439528,196982196627120,205816786251937,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 5 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨5,182,195682153188061,191195034430915,200169271945208,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 5 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨5,183,189881205196795,185329267312870,194433143080720,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 5 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def data184 : Proposal := ⟨5,184,184003397365163,179392271344975,188614523385351,0,0⟩
theorem checked184 : AcceptsUsing corners sharedCharacters (factor 0) data184 := by decide +kernel
def certificate184 : CheckedProposal 0 5 184 := ⟨data184,rfl,rfl,sharedCharacters,corners,checked184⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 5 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 5 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 5 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 5 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 5 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 5 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 5 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 5 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
                ·
                  by_cases h : k = 0 ∧ i = 5 ∧ j = 184
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate184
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

end ABG4.R42SlopeReplayLeaves.G256R005C11
