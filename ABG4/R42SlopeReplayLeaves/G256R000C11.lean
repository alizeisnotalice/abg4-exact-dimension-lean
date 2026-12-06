module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨0,176,240650164986488,236767020497647,244533309475330,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 0 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨0,177,235693721574449,231719842445313,239667600703584,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 0 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨0,178,230625895480927,226562478327949,234689312633905,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 0 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨0,179,225448484677720,221297108781958,229599860573483,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 0 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨0,180,220163790229247,215926463967959,224401116490534,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 0 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨0,181,214774673325792,210453880478192,219095466173392,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 0 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨0,182,209284610886178,204883354772557,213685866999800,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 0 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨0,183,203697746843496,199219589629111,208175904057881,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 0 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def data184 : Proposal := ⟨0,184,198018935442588,193468029279580,202569841605596,0,0⟩
theorem checked184 : AcceptsUsing corners sharedCharacters (factor 0) data184 := by decide +kernel
def certificate184 : CheckedProposal 0 0 184 := ⟨data184,rfl,rfl,sharedCharacters,corners,checked184⟩

def data185 : Proposal := ⟨0,185,192253772099375,187634878160326,196872666038423,0,0⟩
theorem checked185 : AcceptsUsing corners sharedCharacters (factor 0) data185 := by decide +kernel
def certificate185 : CheckedProposal 0 0 185 := ⟨data185,rfl,rfl,sharedCharacters,corners,checked185⟩

def data186 : Proposal := ⟨0,186,186408606705743,181727097684207,191090115727279,0,0⟩
theorem checked186 : AcceptsUsing corners sharedCharacters (factor 0) data186 := by decide +kernel
def certificate186 : CheckedProposal 0 0 186 := ⟨data186,rfl,rfl,sharedCharacters,corners,checked186⟩

def data187 : Proposal := ⟨0,187,180490533857812,175752375311897,185228692403726,0,0⟩
theorem checked187 : AcceptsUsing corners sharedCharacters (factor 0) data187 := by decide +kernel
def certificate187 : CheckedProposal 0 0 187 := ⟨data187,rfl,rfl,sharedCharacters,corners,checked187⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 184
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate184
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 185
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate185
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 186
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate186
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 187
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate187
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
#print axioms checked187

end ABG4.R42SlopeReplayLeaves.G256R000C11
