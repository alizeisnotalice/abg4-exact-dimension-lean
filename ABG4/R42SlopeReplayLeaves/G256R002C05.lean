module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C05

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data80 : Proposal := ⟨2,80,252638051175174,248937529339011,256338573011338,0,0⟩
theorem checked80 : AcceptsUsing corners sharedCharacters (factor 0) data80 := by decide +kernel
def certificate80 : CheckedProposal 0 2 80 := ⟨data80,rfl,rfl,sharedCharacters,corners,checked80⟩

def data81 : Proposal := ⟨2,81,257194982469176,253587782436561,260802182501791,0,0⟩
theorem checked81 : AcceptsUsing corners sharedCharacters (factor 0) data81 := by decide +kernel
def certificate81 : CheckedProposal 0 2 81 := ⟨data81,rfl,rfl,sharedCharacters,corners,checked81⟩

def data82 : Proposal := ⟨2,82,261637220606399,258123332343655,265151108869143,0,0⟩
theorem checked82 : AcceptsUsing corners sharedCharacters (factor 0) data82 := by decide +kernel
def certificate82 : CheckedProposal 0 2 82 := ⟨data82,rfl,rfl,sharedCharacters,corners,checked82⟩

def data83 : Proposal := ⟨2,83,265964813780765,262544053661478,269385573900053,0,0⟩
theorem checked83 : AcceptsUsing corners sharedCharacters (factor 0) data83 := by decide +kernel
def certificate83 : CheckedProposal 0 2 83 := ⟨data83,rfl,rfl,sharedCharacters,corners,checked83⟩

def data84 : Proposal := ⟨2,84,270178005914599,266850044807395,273505967021803,0,0⟩
theorem checked84 : AcceptsUsing corners sharedCharacters (factor 0) data84 := by decide +kernel
def certificate84 : CheckedProposal 0 2 84 := ⟨data84,rfl,rfl,sharedCharacters,corners,checked84⟩

def data85 : Proposal := ⟨2,85,274277204351072,271041592472017,277512816230128,0,0⟩
theorem checked85 : AcceptsUsing corners sharedCharacters (factor 0) data85 := by decide +kernel
def certificate85 : CheckedProposal 0 2 85 := ⟨data85,rfl,rfl,sharedCharacters,corners,checked85⟩

def data86 : Proposal := ⟨2,86,278262951361082,275119140114820,281406762607345,0,0⟩
theorem checked86 : AcceptsUsing corners sharedCharacters (factor 0) data86 := by decide +kernel
def certificate86 : CheckedProposal 0 2 86 := ⟨data86,rfl,rfl,sharedCharacters,corners,checked86⟩

def data87 : Proposal := ⟨2,87,282135899169575,279083260231407,285188538107744,0,0⟩
theorem checked87 : AcceptsUsing corners sharedCharacters (factor 0) data87 := by decide +kernel
def certificate87 : CheckedProposal 0 2 87 := ⟨data87,rfl,rfl,sharedCharacters,corners,checked87⟩

def data88 : Proposal := ⟨2,88,285896788184794,282934630085845,288858946283742,0,0⟩
theorem checked88 : AcceptsUsing corners sharedCharacters (factor 0) data88 := by decide +kernel
def certificate88 : CheckedProposal 0 2 88 := ⟨data88,rfl,rfl,sharedCharacters,corners,checked88⟩

def data89 : Proposal := ⟨2,89,289546428110645,286674010585673,292418845635617,0,0⟩
theorem checked89 : AcceptsUsing corners sharedCharacters (factor 0) data89 := by decide +kernel
def certificate89 : CheckedProposal 0 2 89 := ⟨data89,rfl,rfl,sharedCharacters,corners,checked89⟩

def data90 : Proposal := ⟨2,90,293085681631375,290302227977986,295869135284764,0,0⟩
theorem checked90 : AcceptsUsing corners sharedCharacters (factor 0) data90 := by decide +kernel
def certificate90 : CheckedProposal 0 2 90 := ⟨data90,rfl,rfl,sharedCharacters,corners,checked90⟩

def data91 : Proposal := ⟨2,91,296515450374584,293819075129086,299211825620081,0,0⟩
theorem checked91 : AcceptsUsing corners sharedCharacters (factor 0) data91 := by decide +kernel
def certificate91 : CheckedProposal 0 2 91 := ⟨data91,rfl,rfl,sharedCharacters,corners,checked91⟩

def data92 : Proposal := ⟨2,92,299836662880011,297225543909010,302447781851012,0,0⟩
theorem checked92 : AcceptsUsing corners sharedCharacters (factor 0) data92 := by decide +kernel
def certificate92 : CheckedProposal 0 2 92 := ⟨data92,rfl,rfl,sharedCharacters,corners,checked92⟩

def data93 : Proposal := ⟨2,93,303050264325133,300523652096189,305576876554076,0,0⟩
theorem checked93 : AcceptsUsing corners sharedCharacters (factor 0) data93 := by decide +kernel
def certificate93 : CheckedProposal 0 2 93 := ⟨data93,rfl,rfl,sharedCharacters,corners,checked93⟩

def data94 : Proposal := ⟨2,94,306157207782834,303714349215179,308600066350489,0,0⟩
theorem checked94 : AcceptsUsing corners sharedCharacters (factor 0) data94 := by decide +kernel
def certificate94 : CheckedProposal 0 2 94 := ⟨data94,rfl,rfl,sharedCharacters,corners,checked94⟩

def data95 : Proposal := ⟨2,95,309158446810128,306797976750783,311518916869473,0,0⟩
theorem checked95 : AcceptsUsing corners sharedCharacters (factor 0) data95 := by decide +kernel
def certificate95 : CheckedProposal 0 2 95 := ⟨data95,rfl,rfl,sharedCharacters,corners,checked95⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 80
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate80
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 81
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate81
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 82
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate82
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 83
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate83
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 84
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate84
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 85
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate85
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 86
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate86
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 87
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate87
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 88
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate88
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 89
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate89
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 90
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate90
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 91
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate91
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 92
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate92
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 93
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate93
                            ·
                              by_cases h : k = 0 ∧ i = 2 ∧ j = 94
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate94
                              ·
                                by_cases h : k = 0 ∧ i = 2 ∧ j = 95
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

end ABG4.R42SlopeReplayLeaves.G256R002C05
