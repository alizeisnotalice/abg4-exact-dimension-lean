module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R003C15

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data240 : Proposal := ⟨3,240,5108623979814,5008056929591,5209191030038,0,0⟩
theorem checked240 : AcceptsUsing corners sharedCharacters (factor 0) data240 := by decide +kernel
def certificate240 : CheckedProposal 0 3 240 := ⟨data240,rfl,rfl,sharedCharacters,corners,checked240⟩

def data241 : Proposal := ⟨3,241,5017388586921,4900694795669,5134082378174,0,0⟩
theorem checked241 : AcceptsUsing corners sharedCharacters (factor 0) data241 := by decide +kernel
def certificate241 : CheckedProposal 0 3 241 := ⟨data241,rfl,rfl,sharedCharacters,corners,checked241⟩

def data242 : Proposal := ⟨3,242,4901926599878,4772714282244,5031138917513,0,0⟩
theorem checked242 : AcceptsUsing corners sharedCharacters (factor 0) data242 := by decide +kernel
def certificate242 : CheckedProposal 0 3 242 := ⟨data242,rfl,rfl,sharedCharacters,corners,checked242⟩

def data243 : Proposal := ⟨3,243,4766879265427,4629116567610,4904641963245,0,0⟩
theorem checked243 : AcceptsUsing corners sharedCharacters (factor 0) data243 := by decide +kernel
def certificate243 : CheckedProposal 0 3 243 := ⟨data243,rfl,rfl,sharedCharacters,corners,checked243⟩

def data244 : Proposal := ⟨3,244,4617393974464,4473370192407,4761417756520,0,0⟩
theorem checked244 : AcceptsUsing corners sharedCharacters (factor 0) data244 := by decide +kernel
def certificate244 : CheckedProposal 0 3 244 := ⟨data244,rfl,rfl,sharedCharacters,corners,checked244⟩

def data245 : Proposal := ⟨3,245,4458997019849,4312432616102,4605561423596,0,0⟩
theorem checked245 : AcceptsUsing corners sharedCharacters (factor 0) data245 := by decide +kernel
def certificate245 : CheckedProposal 0 3 245 := ⟨data245,rfl,rfl,sharedCharacters,corners,checked245⟩

def data246 : Proposal := ⟨3,246,4297451071852,4152403873995,4442498269709,0,0⟩
theorem checked246 : AcceptsUsing corners sharedCharacters (factor 0) data246 := by decide +kernel
def certificate246 : CheckedProposal 0 3 246 := ⟨data246,rfl,rfl,sharedCharacters,corners,checked246⟩

def data247 : Proposal := ⟨3,247,4138596347187,3999179149120,4278013545254,0,0⟩
theorem checked247 : AcceptsUsing corners sharedCharacters (factor 0) data247 := by decide +kernel
def certificate247 : CheckedProposal 0 3 247 := ⟨data247,rfl,rfl,sharedCharacters,corners,checked247⟩

def data248 : Proposal := ⟨3,248,3988176666387,3858718935534,4117634397241,0,0⟩
theorem checked248 : AcceptsUsing corners sharedCharacters (factor 0) data248 := by decide +kernel
def certificate248 : CheckedProposal 0 3 248 := ⟨data248,rfl,rfl,sharedCharacters,corners,checked248⟩

def data249 : Proposal := ⟨3,249,3851654143879,3729123712109,3974184575649,0,0⟩
theorem checked249 : AcceptsUsing corners sharedCharacters (factor 0) data249 := by decide +kernel
def certificate249 : CheckedProposal 0 3 249 := ⟨data249,rfl,rfl,sharedCharacters,corners,checked249⟩

def data250 : Proposal := ⟨3,250,3734018919030,3613727963948,3854309874112,0,0⟩
theorem checked250 : AcceptsUsing corners sharedCharacters (factor 0) data250 := by decide +kernel
def certificate250 : CheckedProposal 0 3 250 := ⟨data250,rfl,rfl,sharedCharacters,corners,checked250⟩

def data251 : Proposal := ⟨3,251,3639602778554,3523355175876,3755850381231,0,0⟩
theorem checked251 : AcceptsUsing corners sharedCharacters (factor 0) data251 := by decide +kernel
def certificate251 : CheckedProposal 0 3 251 := ⟨data251,rfl,rfl,sharedCharacters,corners,checked251⟩

def data252 : Proposal := ⟨3,252,3571907324378,3461348964706,3682465684050,0,0⟩
theorem checked252 : AcceptsUsing corners sharedCharacters (factor 0) data252 := by decide +kernel
def certificate252 : CheckedProposal 0 3 252 := ⟨data252,rfl,rfl,sharedCharacters,corners,checked252⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 3 ∧ j = 240
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate240
  ·
    by_cases h : k = 0 ∧ i = 3 ∧ j = 241
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate241
    ·
      by_cases h : k = 0 ∧ i = 3 ∧ j = 242
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate242
      ·
        by_cases h : k = 0 ∧ i = 3 ∧ j = 243
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate243
        ·
          by_cases h : k = 0 ∧ i = 3 ∧ j = 244
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate244
          ·
            by_cases h : k = 0 ∧ i = 3 ∧ j = 245
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate245
            ·
              by_cases h : k = 0 ∧ i = 3 ∧ j = 246
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate246
              ·
                by_cases h : k = 0 ∧ i = 3 ∧ j = 247
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate247
                ·
                  by_cases h : k = 0 ∧ i = 3 ∧ j = 248
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate248
                  ·
                    by_cases h : k = 0 ∧ i = 3 ∧ j = 249
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate249
                    ·
                      by_cases h : k = 0 ∧ i = 3 ∧ j = 250
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate250
                      ·
                        by_cases h : k = 0 ∧ i = 3 ∧ j = 251
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate251
                        ·
                          by_cases h : k = 0 ∧ i = 3 ∧ j = 252
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate252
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
#print axioms checked250
#print axioms checked251
#print axioms checked252

end ABG4.R42SlopeReplayLeaves.G256R003C15
