module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C11

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data176 : Proposal := ⟨8,176,221394768646391,217316745830210,225472791462571,0,0⟩
theorem checked176 : AcceptsUsing corners sharedCharacters (factor 0) data176 := by decide +kernel
def certificate176 : CheckedProposal 0 8 176 := ⟨data176,rfl,rfl,sharedCharacters,corners,checked176⟩

def data177 : Proposal := ⟨8,177,216022154193338,211862177135074,220182131251603,0,0⟩
theorem checked177 : AcceptsUsing corners sharedCharacters (factor 0) data177 := by decide +kernel
def certificate177 : CheckedProposal 0 8 177 := ⟨data177,rfl,rfl,sharedCharacters,corners,checked177⟩

def data178 : Proposal := ⟨8,178,210547925041922,206308846313246,214787003770598,0,0⟩
theorem checked178 : AcceptsUsing corners sharedCharacters (factor 0) data178 := by decide +kernel
def certificate178 : CheckedProposal 0 8 178 := ⟨data178,rfl,rfl,sharedCharacters,corners,checked178⟩

def data179 : Proposal := ⟨8,179,204976156101391,200661390528229,209290921674553,0,0⟩
theorem checked179 : AcceptsUsing corners sharedCharacters (factor 0) data179 := by decide +kernel
def certificate179 : CheckedProposal 0 8 179 := ⟨data179,rfl,rfl,sharedCharacters,corners,checked179⟩

def data180 : Proposal := ⟨8,180,199311654417804,194925219156954,203698089678654,0,0⟩
theorem checked180 : AcceptsUsing corners sharedCharacters (factor 0) data180 := by decide +kernel
def certificate180 : CheckedProposal 0 8 180 := ⟨data180,rfl,rfl,sharedCharacters,corners,checked180⟩

def data181 : Proposal := ⟨8,181,193559998950374,189106543652566,198013454248181,0,0⟩
theorem checked181 : AcceptsUsing corners sharedCharacters (factor 0) data181 := by decide +kernel
def certificate181 : CheckedProposal 0 8 181 := ⟨data181,rfl,rfl,sharedCharacters,corners,checked181⟩

def data182 : Proposal := ⟨8,182,187727564017945,183212386634123,192242741401766,0,0⟩
theorem checked182 : AcceptsUsing corners sharedCharacters (factor 0) data182 := by decide +kernel
def certificate182 : CheckedProposal 0 8 182 := ⟨data182,rfl,rfl,sharedCharacters,corners,checked182⟩

def data183 : Proposal := ⟨8,183,181821520529685,177250563897939,186392477161432,0,0⟩
theorem checked183 : AcceptsUsing corners sharedCharacters (factor 0) data183 := by decide +kernel
def certificate183 : CheckedProposal 0 8 183 := ⟨data183,rfl,rfl,sharedCharacters,corners,checked183⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 176
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate176
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 177
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate177
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 178
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate178
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 179
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate179
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 180
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate180
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 181
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate181
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 182
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate182
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 183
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

end ABG4.R42SlopeReplayLeaves.G256R008C11
