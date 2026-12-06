module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨6,240,5056321945978,4960943584709,5151700307247,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 6 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨6,241,4958064045515,4853465346052,5062662744978,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 6 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨6,242,4842780376803,4732697542990,4952863210615,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 6 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨6,243,4715379570260,4599054369068,4831704771451,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 6 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨6,244,4581054809360,4456941806250,4705167812471,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 6 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨6,245,4445139648123,4314492069586,4575787226661,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 6 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨6,246,4312951553009,4177517992784,4448385113234,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 6 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨6,247,4189625503849,4051429828161,4327821179537,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 6 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨6,248,4079942218164,3941044491868,4218839944461,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 6 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def data249 : Proposal := ⟨6,249,3988157693981,3850593586471,4125721801490,0,0⟩
theorem checked249 : AcceptsUsing corners sharedCharacters (factor 0) data249 := by decide +kernel
def certificate249 : CheckedProposal 0 6 249 := ⟨data249,rfl,rfl,sharedCharacters,corners,checked249⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 249
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate249
                    ·
                      exact none

#print axioms checked240
#print axioms checked241
#print axioms checked242
#print axioms checked243
#print axioms checked244
#print axioms checked245
#print axioms checked246
#print axioms checked247
#print axioms checked248
#print axioms checked249

end ABG4.R42SlopeReplayLeaves.G256R006C15
