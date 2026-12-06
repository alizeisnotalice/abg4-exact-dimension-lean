module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨9,160,290659026008425,287969848602966,293348203413885,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 0) data160 := by decide +kernel
def certificate160 : CheckedProposal 0 9 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨9,161,287029135196495,284253634367470,289804636025520,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 0) data161 := by decide +kernel
def certificate161 : CheckedProposal 0 9 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨9,162,283288445989164,280425929536781,286150962441548,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 0) data162 := by decide +kernel
def certificate162 : CheckedProposal 0 9 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨9,163,279436117586438,276485932959118,282386302213759,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 0) data163 := by decide +kernel
def certificate163 : CheckedProposal 0 9 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨9,164,275471372905437,272432920166625,278509825644249,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 0) data164 := by decide +kernel
def certificate164 : CheckedProposal 0 9 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨9,165,271393516890252,268266263817160,274520769963344,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 0) data165 := by decide +kernel
def certificate165 : CheckedProposal 0 9 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨9,166,267201957711458,263985457301914,270418458121001,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 0) data166 := by decide +kernel
def certificate166 : CheckedProposal 0 9 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨9,167,262896231201674,259590141879000,266202320524347,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 0) data167 := by decide +kernel
def certificate167 : CheckedProposal 0 9 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def data168 : Proposal := ⟨9,168,258476028880505,255080137691110,261871920069901,0,0⟩
theorem checked168 : AcceptsUsing corners sharedCharacters (factor 0) data168 := by decide +kernel
def certificate168 : CheckedProposal 0 9 168 := ⟨data168,rfl,rfl,sharedCharacters,corners,checked168⟩

def data169 : Proposal := ⟨9,169,253941229913588,250455479002993,257426980824182,0,0⟩
theorem checked169 : AcceptsUsing corners sharedCharacters (factor 0) data169 := by decide +kernel
def certificate169 : CheckedProposal 0 9 169 := ⟨data169,rfl,rfl,sharedCharacters,corners,checked169⟩

def data170 : Proposal := ⟨9,170,249291937318832,245716453942590,252867420695074,0,0⟩
theorem checked170 : AcceptsUsing corners sharedCharacters (factor 0) data170 := by decide +kernel
def certificate170 : CheckedProposal 0 9 170 := ⟨data170,rfl,rfl,sharedCharacters,corners,checked170⟩

def data171 : Proposal := ⟨9,171,244528518668954,240863648937108,248193388400800,0,0⟩
theorem checked171 : AcceptsUsing corners sharedCharacters (factor 0) data171 := by decide +kernel
def certificate171 : CheckedProposal 0 9 171 := ⟨data171,rfl,rfl,sharedCharacters,corners,checked171⟩

def data172 : Proposal := ⟨9,172,239651651430979,235897997888120,243405304973837,0,0⟩
theorem checked172 : AcceptsUsing corners sharedCharacters (factor 0) data172 := by decide +kernel
def certificate172 : CheckedProposal 0 9 172 := ⟨data172,rfl,rfl,sharedCharacters,corners,checked172⟩

def data173 : Proposal := ⟨9,173,234662372916410,230820835911547,238503909921273,0,0⟩
theorem checked173 : AcceptsUsing corners sharedCharacters (factor 0) data173 := by decide +kernel
def certificate173 : CheckedProposal 0 9 173 := ⟨data173,rfl,rfl,sharedCharacters,corners,checked173⟩

def data174 : Proposal := ⟨9,174,229562134573614,225633957161172,233490311986055,0,0⟩
theorem checked174 : AcceptsUsing corners sharedCharacters (factor 0) data174 := by decide +kernel
def certificate174 : CheckedProposal 0 9 174 := ⟨data174,rfl,rfl,sharedCharacters,corners,checked174⟩

def data175 : Proposal := ⟨9,175,224352860019084,220339675839606,228366044198563,0,0⟩
theorem checked175 : AcceptsUsing corners sharedCharacters (factor 0) data175 := by decide +kernel
def certificate175 : CheckedProposal 0 9 175 := ⟨data175,rfl,rfl,sharedCharacters,corners,checked175⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 168
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate168
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 169
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate169
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 170
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate170
                      ·
                        by_cases h : k = 0 ∧ i = 9 ∧ j = 171
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate171
                        ·
                          by_cases h : k = 0 ∧ i = 9 ∧ j = 172
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate172
                          ·
                            by_cases h : k = 0 ∧ i = 9 ∧ j = 173
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate173
                            ·
                              by_cases h : k = 0 ∧ i = 9 ∧ j = 174
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate174
                              ·
                                by_cases h : k = 0 ∧ i = 9 ∧ j = 175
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

end ABG4.R42SlopeReplayLeaves.G256R009C10
