module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨8,160,292195481721930,289531748395110,294859215048751,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 0) data160 := by decide +kernel
def certificate160 : CheckedProposal 0 8 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨8,161,288616367937764,285866297303191,291366438572338,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 0) data161 := by decide +kernel
def certificate161 : CheckedProposal 0 8 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨8,162,284926786952612,282089666554984,287763907350239,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 0) data162 := by decide +kernel
def certificate162 : CheckedProposal 0 8 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨8,163,281125877611426,278201029883923,284050725338929,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 0) data163 := by decide +kernel
def certificate163 : CheckedProposal 0 8 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨8,164,277212835396462,274199629819136,280226040973788,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 0) data164 := by decide +kernel
def certificate164 : CheckedProposal 0 8 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨8,165,273186929542815,270084796814405,276289062271225,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 0) data165 := by decide +kernel
def certificate165 : CheckedProposal 0 8 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨8,166,269047522879060,265855971367359,272239074390762,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 0) data166 := by decide +kernel
def certificate166 : CheckedProposal 0 8 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨8,167,264794094727622,261512729478935,268075459976308,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 0) data167 := by decide +kernel
def certificate167 : CheckedProposal 0 8 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def data168 : Proposal := ⟨8,168,260426267210260,257054811806419,263797722614101,0,0⟩
theorem checked168 : AcceptsUsing corners sharedCharacters (factor 0) data168 := by decide +kernel
def certificate168 : CheckedProposal 0 8 168 := ⟨data168,rfl,rfl,sharedCharacters,corners,checked168⟩

def data169 : Proposal := ⟨8,169,255943835301665,252482156849207,259405513754124,0,0⟩
theorem checked169 : AcceptsUsing corners sharedCharacters (factor 0) data169 := by decide +kernel
def certificate169 : CheckedProposal 0 8 169 := ⟨data169,rfl,rfl,sharedCharacters,corners,checked169⟩

def data170 : Proposal := ⟨8,170,251346800952124,247794938466976,254898663437273,0,0⟩
theorem checked170 : AcceptsUsing corners sharedCharacters (factor 0) data170 := by decide +kernel
def certificate170 : CheckedProposal 0 8 170 := ⟨data170,rfl,rfl,sharedCharacters,corners,checked170⟩

def data171 : Proposal := ⟨8,171,246635411550132,242993607954860,250277215145404,0,0⟩
theorem checked171 : AcceptsUsing corners sharedCharacters (factor 0) data171 := by decide +kernel
def certificate171 : CheckedProposal 0 8 171 := ⟨data171,rfl,rfl,sharedCharacters,corners,checked171⟩

def data172 : Proposal := ⟨8,172,241810202906905,238078940777118,245541465036692,0,0⟩
theorem checked172 : AcceptsUsing corners sharedCharacters (factor 0) data172 := by decide +kernel
def certificate172 : CheckedProposal 0 8 172 := ⟨data172,rfl,rfl,sharedCharacters,corners,checked172⟩

def data173 : Proposal := ⟨8,173,236872046804013,233052087874387,240692005733639,0,0⟩
theorem checked173 : AcceptsUsing corners sharedCharacters (factor 0) data173 := by decide +kernel
def certificate173 : CheckedProposal 0 8 173 := ⟨data173,rfl,rfl,sharedCharacters,corners,checked173⟩

def data174 : Proposal := ⟨8,174,231822202937433,227914631193057,235729774681808,0,0⟩
theorem checked174 : AcceptsUsing corners sharedCharacters (factor 0) data174 := by decide +kernel
def certificate174 : CheckedProposal 0 8 174 := ⟨data174,rfl,rfl,sharedCharacters,corners,checked174⟩

def data175 : Proposal := ⟨8,175,226662374799392,222668642720495,230656106878288,0,0⟩
theorem checked175 : AcceptsUsing corners sharedCharacters (factor 0) data175 := by decide +kernel
def certificate175 : CheckedProposal 0 8 175 := ⟨data175,rfl,rfl,sharedCharacters,corners,checked175⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 168
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate168
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 169
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate169
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 170
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate170
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 171
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate171
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 172
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate172
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 173
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate173
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 174
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate174
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 175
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

end ABG4.R42SlopeReplayLeaves.G256R008C10
