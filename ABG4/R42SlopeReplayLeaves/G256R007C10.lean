module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C10

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data160 : Proposal := ⟨7,160,293735273057132,291097634564029,296372911550236,0,0⟩
theorem checked160 : AcceptsUsing corners sharedCharacters (factor 0) data160 := by decide +kernel
def certificate160 : CheckedProposal 0 7 160 := ⟨data160,rfl,rfl,sharedCharacters,corners,checked160⟩

def data161 : Proposal := ⟨7,161,290207339149587,287483382626651,292931295672522,0,0⟩
theorem checked161 : AcceptsUsing corners sharedCharacters (factor 0) data161 := by decide +kernel
def certificate161 : CheckedProposal 0 7 161 := ⟨data161,rfl,rfl,sharedCharacters,corners,checked161⟩

def data162 : Proposal := ⟨7,162,286569290753236,283758285709505,289380295796967,0,0⟩
theorem checked162 : AcceptsUsing corners sharedCharacters (factor 0) data162 := by decide +kernel
def certificate162 : CheckedProposal 0 7 162 := ⟨data162,rfl,rfl,sharedCharacters,corners,checked162⟩

def data163 : Proposal := ⟨7,163,282820248738218,279921495086083,285719002390354,0,0⟩
theorem checked163 : AcceptsUsing corners sharedCharacters (factor 0) data163 := by decide +kernel
def certificate163 : CheckedProposal 0 7 163 := ⟨data163,rfl,rfl,sharedCharacters,corners,checked163⟩

def data164 : Proposal := ⟨7,164,278959383914579,275972223360745,281946544468414,0,0⟩
theorem checked164 : AcceptsUsing corners sharedCharacters (factor 0) data164 := by decide +kernel
def certificate164 : CheckedProposal 0 7 164 := ⟨data164,rfl,rfl,sharedCharacters,corners,checked164⟩

def data165 : Proposal := ⟨7,165,274985933013746,271909762350367,278062103677124,0,0⟩
theorem checked165 : AcceptsUsing corners sharedCharacters (factor 0) data165 := by decide +kernel
def certificate165 : CheckedProposal 0 7 165 := ⟨data165,rfl,rfl,sharedCharacters,corners,checked165⟩

def data166 : Proposal := ⟨7,166,270899217237601,267733503787796,274064930687405,0,0⟩
theorem checked166 : AcceptsUsing corners sharedCharacters (factor 0) data166 := by decide +kernel
def certificate166 : CheckedProposal 0 7 166 := ⟨data166,rfl,rfl,sharedCharacters,corners,checked166⟩

def data167 : Proposal := ⟨7,167,266698663697742,263442963186393,269954364209092,0,0⟩
theorem checked167 : AcceptsUsing corners sharedCharacters (factor 0) data167 := by decide +kernel
def certificate167 : CheckedProposal 0 7 167 := ⟨data167,rfl,rfl,sharedCharacters,corners,checked167⟩

def data168 : Proposal := ⟨7,168,262383830081465,259037807212794,265729852950136,0,0⟩
theorem checked168 : AcceptsUsing corners sharedCharacters (factor 0) data168 := by decide +kernel
def certificate168 : CheckedProposal 0 7 168 := ⟨data168,rfl,rfl,sharedCharacters,corners,checked168⟩

def data169 : Proposal := ⟨7,169,257954432883946,254517884907979,261390980859914,0,0⟩
theorem checked169 : AcceptsUsing corners sharedCharacters (factor 0) data169 := by decide +kernel
def certificate169 : CheckedProposal 0 7 169 := ⟨data169,rfl,rfl,sharedCharacters,corners,checked169⟩

def data170 : Proposal := ⟨7,170,253410379532467,249883263068142,256937495996793,0,0⟩
theorem checked170 : AcceptsUsing corners sharedCharacters (factor 0) data170 := by decide +kernel
def certificate170 : CheckedProposal 0 7 170 := ⟨data170,rfl,rfl,sharedCharacters,corners,checked170⟩

def data171 : Proposal := ⟨7,171,248751804690631,245134266037279,252369343343983,0,0⟩
theorem checked171 : AcceptsUsing corners sharedCharacters (factor 0) data171 := by decide +kernel
def certificate171 : CheckedProposal 0 7 171 := ⟨data171,rfl,rfl,sharedCharacters,corners,checked171⟩

def data172 : Proposal := ⟨7,172,243979110958960,240271520061798,247686701856122,0,0⟩
theorem checked172 : AcceptsUsing corners sharedCharacters (factor 0) data172 := by decide +kernel
def certificate172 : CheckedProposal 0 7 172 := ⟨data172,rfl,rfl,sharedCharacters,corners,checked172⟩

def data173 : Proposal := ⟨7,173,239093014071024,235296002199698,242890025942349,0,0⟩
theorem checked173 : AcceptsUsing corners sharedCharacters (factor 0) data173 := by decide +kernel
def certificate173 : CheckedProposal 0 7 173 := ⟨data173,rfl,rfl,sharedCharacters,corners,checked173⟩

def data174 : Proposal := ⟨7,174,234094592507267,230209093547321,237980091467214,0,0⟩
theorem checked174 : AcceptsUsing corners sharedCharacters (factor 0) data174 := by decide +kernel
def certificate174 : CheckedProposal 0 7 174 := ⟨data174,rfl,rfl,sharedCharacters,corners,checked174⟩

def data175 : Proposal := ⟨7,175,228985341196041,225012636227734,232958046164348,0,0⟩
theorem checked175 : AcceptsUsing corners sharedCharacters (factor 0) data175 := by decide +kernel
def certificate175 : CheckedProposal 0 7 175 := ⟨data175,rfl,rfl,sharedCharacters,corners,checked175⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 160
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate160
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 161
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate161
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 162
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate162
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 163
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate163
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 164
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate164
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 165
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate165
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 166
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate166
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 167
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate167
                ·
                  by_cases h : k = 0 ∧ i = 7 ∧ j = 168
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate168
                  ·
                    by_cases h : k = 0 ∧ i = 7 ∧ j = 169
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate169
                    ·
                      by_cases h : k = 0 ∧ i = 7 ∧ j = 170
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate170
                      ·
                        by_cases h : k = 0 ∧ i = 7 ∧ j = 171
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate171
                        ·
                          by_cases h : k = 0 ∧ i = 7 ∧ j = 172
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate172
                          ·
                            by_cases h : k = 0 ∧ i = 7 ∧ j = 173
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate173
                            ·
                              by_cases h : k = 0 ∧ i = 7 ∧ j = 174
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate174
                              ·
                                by_cases h : k = 0 ∧ i = 7 ∧ j = 175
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

end ABG4.R42SlopeReplayLeaves.G256R007C10
