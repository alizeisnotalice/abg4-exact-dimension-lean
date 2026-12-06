module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨1,160,303000982316741,300525438290325,305476526343157,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 0) data160 := by decide +kernel
def certificate160 : CheckedProposal 0 1 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨1,161,299786562201522,297227350118786,302345774284257,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 0) data161 := by decide +kernel
def certificate161 : CheckedProposal 0 1 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨1,162,296464507764252,293820903129037,299108112399466,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 0) data162 := by decide +kernel
def certificate162 : CheckedProposal 0 1 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨1,163,293033874658004,290304310857052,295763438458956,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 0) data163 := by decide +kernel
def certificate163 : CheckedProposal 0 1 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨1,164,289493735351336,286676131387939,292311339314734,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 0) data164 := by decide +kernel
def certificate164 : CheckedProposal 0 1 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨1,165,285843189425407,282936790701340,288749588149475,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 0) data165 := by decide +kernel
def certificate165 : CheckedProposal 0 1 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨1,166,282081375629433,279085462521211,285077288737655,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 0) data166 := by decide +kernel
def certificate166 : CheckedProposal 0 1 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨1,167,278207485943160,275121385892042,281293585994278,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 0) data167 := by decide +kernel
def certificate167 : CheckedProposal 0 1 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def data168 : Proposal := ⟨1,168,274220781918440,271043883477923,277397680358957,0,0⟩
theorem checked168 : AcceptsUsing corners sharedCharacters (factor 0) data168 := by decide +kernel
def certificate168 : CheckedProposal 0 1 168 := ⟨data168,rfl,rfl,sharedCharacters,corners,checked168⟩

def data169 : Proposal := ⟨1,169,270120613593161,266852382681571,273388844504752,0,0⟩
theorem checked169 : AcceptsUsing corners sharedCharacters (factor 0) data169 := by decide +kernel
def certificate169 : CheckedProposal 0 1 169 := ⟨data169,rfl,rfl,sharedCharacters,corners,checked169⟩

def data170 : Proposal := ⟨1,170,265906441287305,262546439904694,269266442669916,0,0⟩
theorem checked170 : AcceptsUsing corners sharedCharacters (factor 0) data170 := by decide +kernel
def certificate170 : CheckedProposal 0 1 170 := ⟨data170,rfl,rfl,sharedCharacters,corners,checked170⟩

def data171 : Proposal := ⟨1,171,261577860599482,258125768271811,265029952927154,0,0⟩
theorem checked171 : AcceptsUsing corners sharedCharacters (factor 0) data171 := by decide +kernel
def certificate171 : CheckedProposal 0 1 171 := ⟨data171,rfl,rfl,sharedCharacters,corners,checked171⟩

def data172 : Proposal := ⟨1,172,257134630918501,253590269123800,260678992713201,0,0⟩
theorem checked172 : AcceptsUsing corners sharedCharacters (factor 0) data172 := by decide +kernel
def certificate172 : CheckedProposal 0 1 172 := ⟨data172,rfl,rfl,sharedCharacters,corners,checked172⟩

def data173 : Proposal := ⟨1,173,252576707742316,248940067547755,256213347936878,0,0⟩
theorem checked173 : AcceptsUsing corners sharedCharacters (factor 0) data173 := by decide +kernel
def certificate173 : CheckedProposal 0 1 173 := ⟨data173,rfl,rfl,sharedCharacters,corners,checked173⟩

def data174 : Proposal := ⟨1,174,247904279048527,244175552136986,251633005960067,0,0⟩
theorem checked174 : AcceptsUsing corners sharedCharacters (factor 0) data174 := by decide +kernel
def certificate174 : CheckedProposal 0 1 174 := ⟨data174,rfl,rfl,sharedCharacters,corners,checked174⟩

def data175 : Proposal := ⟨1,175,243117805876605,239297419057812,246938192695398,0,0⟩
theorem checked175 : AcceptsUsing corners sharedCharacters (factor 0) data175 := by decide +kernel
def certificate175 : CheckedProposal 0 1 175 := ⟨data175,rfl,rfl,sharedCharacters,corners,checked175⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 168
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate168
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 169
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate169
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 170
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate170
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 171
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate171
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 172
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate172
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 173
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate173
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 174
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate174
                              ·
                                by_cases h : k = 0 ∧ i = 1 ∧ j = 175
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate175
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
#print axioms checked168
#print axioms checked169
#print axioms checked170
#print axioms checked171
#print axioms checked172
#print axioms checked173
#print axioms checked174
#print axioms checked175

end ABG4.R42SlopeReplayLeaves.G256R001C10
