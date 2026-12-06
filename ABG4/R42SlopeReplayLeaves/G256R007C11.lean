module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨7,176,223767228626153,219708993159714,227825464092592,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 7 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨7,177,218442756242294,214301109081270,222584403403318,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 7 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨7,178,213015018423136,208792570631216,217237466215056,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 7 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨7,179,207487760651185,203187662505506,211787858796864,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 7 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨7,180,201865432689961,197491415834740,206239449545181,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 7 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨7,181,196153232730275,191709644041709,200596821418841,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 7 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨7,182,190357137631449,185848960643121,194865314619777,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 7 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨7,183,184483913687408,179916772917298,189051054457517,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 7 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 183
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate183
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

end ABG4.R42SlopeReplayLeaves.G256R007C11
