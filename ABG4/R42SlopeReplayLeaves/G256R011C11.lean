module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R011C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨11,176,214373932560590,210247370098902,218500495022279,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 11 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨11,177,208865610523374,204662285551741,213068935495008,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 11 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨11,178,203261508716418,198985067617420,207537949815417,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 11 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨11,179,197566772203051,193221491683544,201912052722557,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 11 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨11,180,191787356821015,187378174617871,196196539024158,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 11 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨11,181,185930050824247,181462580870847,190397520777647,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 11 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 11 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 11 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 11 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 11 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 11 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 11 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              exact none

#print axioms checked176
#print axioms checked177
#print axioms checked178
#print axioms checked179
#print axioms checked180
#print axioms checked181

end ABG4.R42SlopeReplayLeaves.G256R011C11
