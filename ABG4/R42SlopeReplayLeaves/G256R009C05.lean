module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C05

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data80 : Proposal := ⟨9,80,269311982508876,265845480571856,272778484445896,0,0⟩
theorem checked80 : AcceptsUsing corners sharedCharacters (factor 0) data80 := by decide +kernel
def certificate80 : CheckedProposal 0 9 80 := ⟨data80,rfl,rfl,sharedCharacters,corners,checked80⟩

def data81 : Proposal := ⟨9,81,273446623493018,270074523088393,276818723897643,0,0⟩
theorem checked81 : AcceptsUsing corners sharedCharacters (factor 0) data81 := by decide +kernel
def certificate81 : CheckedProposal 0 9 81 := ⟨data81,rfl,rfl,sharedCharacters,corners,checked81⟩

def data82 : Proposal := ⟨9,82,277467842877714,274189565196689,280746120558739,0,0⟩
theorem checked82 : AcceptsUsing corners sharedCharacters (factor 0) data82 := by decide +kernel
def certificate82 : CheckedProposal 0 9 82 := ⟨data82,rfl,rfl,sharedCharacters,corners,checked82⟩

def data83 : Proposal := ⟨9,83,281376286949561,278191166012391,284561407886730,0,0⟩
theorem checked83 : AcceptsUsing corners sharedCharacters (factor 0) data83 := by decide +kernel
def certificate83 : CheckedProposal 0 9 83 := ⟨data83,rfl,rfl,sharedCharacters,corners,checked83⟩

def data84 : Proposal := ⟨9,84,285172694239332,282079994818943,288265393659721,0,0⟩
theorem checked84 : AcceptsUsing corners sharedCharacters (factor 0) data84 := by decide +kernel
def certificate84 : CheckedProposal 0 9 84 := ⟨data84,rfl,rfl,sharedCharacters,corners,checked84⟩

def data85 : Proposal := ⟨9,85,288857875809709,285856808923028,291858942696389,0,0⟩
theorem checked85 : AcceptsUsing corners sharedCharacters (factor 0) data85 := by decide +kernel
def certificate85 : CheckedProposal 0 9 85 := ⟨data85,rfl,rfl,sharedCharacters,corners,checked85⟩

def data86 : Proposal := ⟨9,86,292432698265398,289522434505087,295342962025709,0,0⟩
theorem checked86 : AcceptsUsing corners sharedCharacters (factor 0) data86 := by decide +kernel
def certificate86 : CheckedProposal 0 9 86 := ⟨data86,rfl,rfl,sharedCharacters,corners,checked86⟩

def data87 : Proposal := ⟨9,87,295898069167210,293077668183213,298718470151207,0,0⟩
theorem checked87 : AcceptsUsing corners sharedCharacters (factor 0) data87 := by decide +kernel
def certificate87 : CheckedProposal 0 9 87 := ⟨data87,rfl,rfl,sharedCharacters,corners,checked87⟩

def data88 : Proposal := ⟨9,88,299254924556450,296521801092941,301988048019958,0,0⟩
theorem checked88 : AcceptsUsing corners sharedCharacters (factor 0) data88 := by decide +kernel
def certificate88 : CheckedProposal 0 9 88 := ⟨data88,rfl,rfl,sharedCharacters,corners,checked88⟩

def data89 : Proposal := ⟨9,89,302504218322729,299857218889697,305151217755760,0,0⟩
theorem checked89 : AcceptsUsing corners sharedCharacters (factor 0) data89 := by decide +kernel
def certificate89 : CheckedProposal 0 9 89 := ⟨data89,rfl,rfl,sharedCharacters,corners,checked89⟩

def data90 : Proposal := ⟨9,90,305646913175270,303085223979449,308208602371091,0,0⟩
theorem checked90 : AcceptsUsing corners sharedCharacters (factor 0) data90 := by decide +kernel
def certificate90 : CheckedProposal 0 9 90 := ⟨data90,rfl,rfl,sharedCharacters,corners,checked90⟩

def data91 : Proposal := ⟨9,91,308683973003966,306206700394324,311161245613608,0,0⟩
theorem checked91 : AcceptsUsing corners sharedCharacters (factor 0) data91 := by decide +kernel
def certificate91 : CheckedProposal 0 9 91 := ⟨data91,rfl,rfl,sharedCharacters,corners,checked91⟩

def data92 : Proposal := ⟨9,92,311616356441069,309221962046845,314010750835293,0,0⟩
theorem checked92 : AcceptsUsing corners sharedCharacters (factor 0) data92 := by decide +kernel
def certificate92 : CheckedProposal 0 9 92 := ⟨data92,rfl,rfl,sharedCharacters,corners,checked92⟩

def data93 : Proposal := ⟨9,93,314445011457177,312132731490315,316757291424038,0,0⟩
theorem checked93 : AcceptsUsing corners sharedCharacters (factor 0) data93 := by decide +kernel
def certificate93 : CheckedProposal 0 9 93 := ⟨data93,rfl,rfl,sharedCharacters,corners,checked93⟩

def data94 : Proposal := ⟨9,94,317170870845852,314939954223653,319401787468051,0,0⟩
theorem checked94 : AcceptsUsing corners sharedCharacters (factor 0) data94 := by decide +kernel
def certificate94 : CheckedProposal 0 9 94 := ⟨data94,rfl,rfl,sharedCharacters,corners,checked94⟩

def data95 : Proposal := ⟨9,95,319794848469843,317644559620373,321945137319313,0,0⟩
theorem checked95 : AcceptsUsing corners sharedCharacters (factor 0) data95 := by decide +kernel
def certificate95 : CheckedProposal 0 9 95 := ⟨data95,rfl,rfl,sharedCharacters,corners,checked95⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 80
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate80
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 81
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate81
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 82
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate82
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 83
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate83
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 84
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate84
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 85
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate85
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 86
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate86
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 87
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate87
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 88
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate88
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 89
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate89
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 90
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate90
                      ·
                        by_cases h : k = 0 ∧ i = 9 ∧ j = 91
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate91
                        ·
                          by_cases h : k = 0 ∧ i = 9 ∧ j = 92
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate92
                          ·
                            by_cases h : k = 0 ∧ i = 9 ∧ j = 93
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate93
                            ·
                              by_cases h : k = 0 ∧ i = 9 ∧ j = 94
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate94
                              ·
                                by_cases h : k = 0 ∧ i = 9 ∧ j = 95
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate95
                                ·
                                  exact none

#print axioms checked80
#print axioms checked81
#print axioms checked82
#print axioms checked83
#print axioms checked84
#print axioms checked85
#print axioms checked86
#print axioms checked87
#print axioms checked88
#print axioms checked89
#print axioms checked90
#print axioms checked91
#print axioms checked92
#print axioms checked93
#print axioms checked94
#print axioms checked95

end ABG4.R42SlopeReplayLeaves.G256R009C05
