module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R157C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨157,160,172943686970023,171541224825423,174346149114622,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 2) data160 := by decide +kernel
def certificate160 : CheckedProposal 2 157 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨157,161,174281874366965,172881026454185,175682722279745,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 2) data161 := by decide +kernel
def certificate161 : CheckedProposal 2 157 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨157,162,175620524072209,174221441692384,177019606452034,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 2) data162 := by decide +kernel
def certificate162 : CheckedProposal 2 157 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨157,163,176959463844910,175562296797256,178356630892564,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 2) data163 := by decide +kernel
def certificate163 : CheckedProposal 2 157 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨157,164,178298522417936,176903418826061,179693626009812,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 2) data164 := by decide +kernel
def certificate164 : CheckedProposal 2 157 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨157,165,179637529697189,178244635845437,181030423548942,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 2) data165 := by decide +kernel
def certificate165 : CheckedProposal 2 157 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨157,166,180976316951213,179585777131205,182366856771220,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 2) data166 := by decide +kernel
def certificate166 : CheckedProposal 2 157 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨157,167,182314716990837,180926673358338,183702760623335,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 2) data167 := by decide +kernel
def certificate167 : CheckedProposal 2 157 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 157 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 2 ∧ i = 157 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 2 ∧ i = 157 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 2 ∧ i = 157 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 2 ∧ i = 157 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 2 ∧ i = 157 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 2 ∧ i = 157 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 2 ∧ i = 157 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  exact none

#print axioms checked160
#print axioms checked161
#print axioms checked162
#print axioms checked163
#print axioms checked164
#print axioms checked165
#print axioms checked166
#print axioms checked167

end ABG4.R42SlopeReplayLeaves.G1024R157C10
