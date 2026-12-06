module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data197 : Proposal := ⟨9,197,93901104560149,89366479311069,98435729809229,0,0⟩
theorem checked197 : AcceptsUsing corners sharedCharacters (factor 0) data197 := by decide +kernel
def certificate197 : CheckedProposal 0 9 197 := ⟨data197,rfl,rfl,sharedCharacters,corners,checked197⟩

def data198 : Proposal := ⟨9,198,87980893078570,83490136414536,92471649742604,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 9 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨9,199,82112425629767,77668817434435,86556033825098,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 9 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨9,200,76299991030300,71907404102993,80692577957606,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 9 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨9,201,70549236536521,66212705387798,74885767685244,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 9 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨9,202,64868016662942,60594396820702,69141636505182,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 9 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨9,203,59267356751897,55066059851649,63468653652146,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 9 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨9,204,53762500520997,49646272020745,57878729021250,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 9 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨9,205,48373975242368,44359648381077,52388302103659,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 9 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨9,206,43128548566431,39237655719181,47019441413680,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 9 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨9,207,38059864203942,34318916068634,41800812339251,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 9 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 197
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate197
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 198
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate198
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 199
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate199
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 200
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate200
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 201
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate201
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 202
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate202
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 203
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate203
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 204
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate204
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 205
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate205
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 206
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate206
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 207
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate207
                      ·
                        exact none

#print axioms checked197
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

end ABG4.R42SlopeReplayLeaves.G256R009C12
