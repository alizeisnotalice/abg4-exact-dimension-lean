module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨2,160,301456855510212,298953248310524,303960462709900,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 0) data160 := by decide +kernel
def certificate160 : CheckedProposal 0 2 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨2,161,298189567363960,295602165294151,300776969433770,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 0) data161 := by decide +kernel
def certificate161 : CheckedProposal 0 2 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨2,162,294814194068782,292142281807161,297486106330403,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 0) data162 := by decide +kernel
def certificate162 : CheckedProposal 0 2 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨2,163,291329797582509,288570779311821,294088815853196,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 0) data163 := by decide +kernel
def certificate163 : CheckedProposal 0 2 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨2,164,287735461432921,284888277167599,290582645698243,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 0) data164 := by decide +kernel
def certificate164 : CheckedProposal 0 2 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨2,165,284030301840950,281094217077042,286966386604858,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 0) data165 := by decide +kernel
def certificate165 : CheckedProposal 0 2 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨2,166,280213480722156,277187801100135,283239160344177,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 0) data166 := by decide +kernel
def certificate166 : CheckedProposal 0 2 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨2,167,276284220827394,273168305073152,279400136581636,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 0) data167 := by decide +kernel
def certificate167 : CheckedProposal 0 2 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def data168 : Proposal := ⟨2,168,272241823306359,269035098243566,275448548369153,0,0⟩
theorem checked168 : AcceptsUsing corners sharedCharacters (factor 0) data168 := by decide +kernel
def certificate168 : CheckedProposal 0 2 168 := ⟨data168,rfl,rfl,sharedCharacters,corners,checked168⟩

def data169 : Proposal := ⟨2,169,268085687997133,264787665885952,271383710108314,0,0⟩
theorem checked169 : AcceptsUsing corners sharedCharacters (factor 0) data169 := by decide +kernel
def certificate169 : CheckedProposal 0 2 169 := ⟨data169,rfl,rfl,sharedCharacters,corners,checked169⟩

def data170 : Proposal := ⟨2,170,263815336758278,260425635224233,267205038292323,0,0⟩
theorem checked170 : AcceptsUsing corners sharedCharacters (factor 0) data170 := by decide +kernel
def certificate170 : CheckedProposal 0 2 170 := ⟨data170,rfl,rfl,sharedCharacters,corners,checked170⟩

def data171 : Proposal := ⟨2,171,259430440163509,255948804979492,262912075347525,0,0⟩
theorem checked171 : AcceptsUsing corners sharedCharacters (factor 0) data171 := by decide +kernel
def certificate171 : CheckedProposal 0 2 171 := ⟨data171,rfl,rfl,sharedCharacters,corners,checked171⟩

def data172 : Proposal := ⟨2,172,254930847867413,251357178836745,258504516898081,0,0⟩
theorem checked172 : AcceptsUsing corners sharedCharacters (factor 0) data172 := by decide +kernel
def certificate172 : CheckedProposal 0 2 172 := ⟨data172,rfl,rfl,sharedCharacters,corners,checked172⟩

def data173 : Proposal := ⟨2,173,250316622917284,246651003070107,253982242764460,0,0⟩
theorem checked173 : AcceptsUsing corners sharedCharacters (factor 0) data173 := by decide +kernel
def certificate173 : CheckedProposal 0 2 173 := ⟨data173,rfl,rfl,sharedCharacters,corners,checked173⟩

def data174 : Proposal := ⟨2,174,245588080222247,241830808473638,249345351970857,0,0⟩
theorem checked174 : AcceptsUsing corners sharedCharacters (factor 0) data174 := by decide +kernel
def certificate174 : CheckedProposal 0 2 174 := ⟨data174,rfl,rfl,sharedCharacters,corners,checked174⟩

def data175 : Proposal := ⟨2,175,240745829285770,236897456602131,244594201969410,0,0⟩
theorem checked175 : AcceptsUsing corners sharedCharacters (factor 0) data175 := by decide +kernel
def certificate175 : CheckedProposal 0 2 175 := ⟨data175,rfl,rfl,sharedCharacters,corners,checked175⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 168
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate168
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 169
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate169
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 170
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate170
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 171
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate171
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 172
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate172
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 173
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate173
                            ·
                              by_cases h : k = 0 ∧ i = 2 ∧ j = 174
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate174
                              ·
                                by_cases h : k = 0 ∧ i = 2 ∧ j = 175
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

end ABG4.R42SlopeReplayLeaves.G256R002C10
