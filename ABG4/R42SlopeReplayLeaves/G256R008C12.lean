module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data198 : Proposal := ⟨8,198,90500138706634,85948556330997,95051721082272,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 8 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨8,199,84590904477825,80082869052125,89098939903525,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 8 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨8,200,78734228847076,74273318186097,83195139508056,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 8 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨8,201,72935242037155,68526000937597,77344483136712,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 8 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨8,202,67200972786459,62849554574847,71552390998071,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 8 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨8,203,61541284027937,57256181149879,65826386905996,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 8 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨8,204,55969913510500,51762753081983,60177073939017,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 8 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨8,205,50505569105290,46391921307549,54619216903032,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 8 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨8,206,45172977125223,41173077293781,49172876956664,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 8 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨8,207,40003702258829,36142919155361,43864485362297,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 8 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 198
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate198
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 199
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate199
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 200
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate200
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 201
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate201
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 202
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate202
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 203
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate203
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 204
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate204
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 205
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate205
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 206
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate206
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 207
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate207
                    ·
                      exact none

#print axioms checked198
#print axioms checked199
#print axioms checked200
#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R008C12
