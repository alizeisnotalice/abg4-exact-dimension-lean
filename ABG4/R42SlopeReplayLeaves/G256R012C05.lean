module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C05

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data80 : Proposal := ⟨12,80,276421239052814,273063029371415,279779448734214,0,0⟩
theorem checked80 : AcceptsUsing corners sharedCharacters (factor 0) data80 := by decide +kernel
def certificate80 : CheckedProposal 0 12 80 := ⟨data80,rfl,rfl,sharedCharacters,corners,checked80⟩

def data81 : Proposal := ⟨12,81,280368317457527,277104340226469,283632294688586,0,0⟩
theorem checked81 : AcceptsUsing corners sharedCharacters (factor 0) data81 := by decide +kernel
def certificate81 : CheckedProposal 0 12 81 := ⟨data81,rfl,rfl,sharedCharacters,corners,checked81⟩

def data82 : Proposal := ⟨12,82,284203364941201,281032865791051,287373864091351,0,0⟩
theorem checked82 : AcceptsUsing corners sharedCharacters (factor 0) data82 := by decide +kernel
def certificate82 : CheckedProposal 0 12 82 := ⟨data82,rfl,rfl,sharedCharacters,corners,checked82⟩

def data83 : Proposal := ⟨12,83,287927181438225,284849348037827,291005014838624,0,0⟩
theorem checked83 : AcceptsUsing corners sharedCharacters (factor 0) data83 := by decide +kernel
def certificate83 : CheckedProposal 0 12 83 := ⟨data83,rfl,rfl,sharedCharacters,corners,checked83⟩

def data84 : Proposal := ⟨12,84,291540626544349,288554602749396,294526650339302,0,0⟩
theorem checked84 : AcceptsUsing corners sharedCharacters (factor 0) data84 := by decide +kernel
def certificate84 : CheckedProposal 0 12 84 := ⟨data84,rfl,rfl,sharedCharacters,corners,checked84⟩

def data85 : Proposal := ⟨12,85,295044604224269,292149502193180,297939706255357,0,0⟩
theorem checked85 : AcceptsUsing corners sharedCharacters (factor 0) data85 := by decide +kernel
def certificate85 : CheckedProposal 0 12 85 := ⟨data85,rfl,rfl,sharedCharacters,corners,checked85⟩

def data86 : Proposal := ⟨12,86,298440049743947,295634191853530,301245907634363,0,0⟩
theorem checked86 : AcceptsUsing corners sharedCharacters (factor 0) data86 := by decide +kernel
def certificate86 : CheckedProposal 0 12 86 := ⟨data86,rfl,rfl,sharedCharacters,corners,checked86⟩

def data87 : Proposal := ⟨12,87,301727918543778,299009059432407,304446777655148,0,0⟩
theorem checked87 : AcceptsUsing corners sharedCharacters (factor 0) data87 := by decide +kernel
def certificate87 : CheckedProposal 0 12 87 := ⟨data87,rfl,rfl,sharedCharacters,corners,checked87⟩

def data88 : Proposal := ⟨12,88,304909176797884,302276468936524,307541884659244,0,0⟩
theorem checked88 : AcceptsUsing corners sharedCharacters (factor 0) data88 := by decide +kernel
def certificate88 : CheckedProposal 0 12 88 := ⟨data88,rfl,rfl,sharedCharacters,corners,checked88⟩

def data89 : Proposal := ⟨12,89,307984793432963,305437389414163,310532197451762,0,0⟩
theorem checked89 : AcceptsUsing corners sharedCharacters (factor 0) data89 := by decide +kernel
def certificate89 : CheckedProposal 0 12 89 := ⟨data89,rfl,rfl,sharedCharacters,corners,checked89⟩

def data90 : Proposal := ⟨12,90,310955733406597,308492354373239,313419112439955,0,0⟩
theorem checked90 : AcceptsUsing corners sharedCharacters (factor 0) data90 := by decide +kernel
def certificate90 : CheckedProposal 0 12 90 := ⟨data90,rfl,rfl,sharedCharacters,corners,checked90⟩

def data91 : Proposal := ⟨12,91,313822952069273,311442403737910,316203500400636,0,0⟩
theorem checked91 : AcceptsUsing corners sharedCharacters (factor 0) data91 := by decide +kernel
def certificate91 : CheckedProposal 0 12 91 := ⟨data91,rfl,rfl,sharedCharacters,corners,checked91⟩

def data92 : Proposal := ⟨12,92,316587390456496,314288886614287,318885894298706,0,0⟩
theorem checked92 : AcceptsUsing corners sharedCharacters (factor 0) data92 := by decide +kernel
def certificate92 : CheckedProposal 0 12 92 := ⟨data92,rfl,rfl,sharedCharacters,corners,checked92⟩

def data93 : Proposal := ⟨12,93,319249971377218,317032741224768,321467201529669,0,0⟩
theorem checked93 : AcceptsUsing corners sharedCharacters (factor 0) data93 := by decide +kernel
def certificate93 : CheckedProposal 0 12 93 := ⟨data93,rfl,rfl,sharedCharacters,corners,checked93⟩

def data94 : Proposal := ⟨12,94,321811596182422,319674886760550,323948305604293,0,0⟩
theorem checked94 : AcceptsUsing corners sharedCharacters (factor 0) data94 := by decide +kernel
def certificate94 : CheckedProposal 0 12 94 := ⟨data94,rfl,rfl,sharedCharacters,corners,checked94⟩

def data95 : Proposal := ⟨12,95,324273142113282,322216220291960,326330063934604,0,0⟩
theorem checked95 : AcceptsUsing corners sharedCharacters (factor 0) data95 := by decide +kernel
def certificate95 : CheckedProposal 0 12 95 := ⟨data95,rfl,rfl,sharedCharacters,corners,checked95⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 80
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate80
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 81
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate81
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 82
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate82
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 83
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate83
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 84
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate84
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 85
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate85
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 86
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate86
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 87
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate87
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 88
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate88
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 89
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate89
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 90
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate90
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 91
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate91
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 92
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate92
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 93
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate93
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 94
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate94
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 95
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

end ABG4.R42SlopeReplayLeaves.G256R012C05
