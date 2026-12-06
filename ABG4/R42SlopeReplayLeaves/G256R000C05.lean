module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C05

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data80 : Proposal := ⟨0,80,247873140675088,244111213892975,251635067457202,0,0⟩
theorem checked80 : AcceptsUsing corners sharedCharacters (factor 0) data80 := by decide +kernel
def certificate80 : CheckedProposal 0 0 80 := ⟨data80,rfl,rfl,sharedCharacters,corners,checked80⟩

def data81 : Proposal := ⟨0,81,252546061132336,248876732938827,256215389325845,0,0⟩
theorem checked81 : AcceptsUsing corners sharedCharacters (factor 0) data81 := by decide +kernel
def certificate81 : CheckedProposal 0 0 81 := ⟨data81,rfl,rfl,sharedCharacters,corners,checked81⟩

def data82 : Proposal := ⟨0,82,257104478093261,253527945535398,260681010651125,0,0⟩
theorem checked82 : AcceptsUsing corners sharedCharacters (factor 0) data82 := by decide +kernel
def certificate82 : CheckedProposal 0 0 82 := ⟨data82,rfl,rfl,sharedCharacters,corners,checked82⟩

def data83 : Proposal := ⟨0,83,261548201536195,258064458489077,265031944583313,0,0⟩
theorem checked83 : AcceptsUsing corners sharedCharacters (factor 0) data83 := by decide +kernel
def certificate83 : CheckedProposal 0 0 83 := ⟨data83,rfl,rfl,sharedCharacters,corners,checked83⟩

def data84 : Proposal := ⟨0,84,265877274109509,262486142532003,269268405687014,0,0⟩
theorem checked84 : AcceptsUsing corners sharedCharacters (factor 0) data84 := by decide +kernel
def certificate84 : CheckedProposal 0 0 84 := ⟨data84,rfl,rfl,sharedCharacters,corners,checked84⟩

def data85 : Proposal := ⟨0,85,270091934760892,266793092563922,273390776957861,0,0⟩
theorem checked85 : AcceptsUsing corners sharedCharacters (factor 0) data85 := by decide +kernel
def certificate85 : CheckedProposal 0 0 85 := ⟨data85,rfl,rfl,sharedCharacters,corners,checked85⟩

def data86 : Proposal := ⟨0,86,274192586412884,270985592111763,277399580714005,0,0⟩
theorem checked86 : AcceptsUsing corners sharedCharacters (factor 0) data86 := by decide +kernel
def certificate86 : CheckedProposal 0 0 86 := ⟨data86,rfl,rfl,sharedCharacters,corners,checked86⟩

def data87 : Proposal := ⟨0,87,278179767442236,275064081817058,281295453067414,0,0⟩
theorem checked87 : AcceptsUsing corners sharedCharacters (factor 0) data87 := by decide +kernel
def certificate87 : CheckedProposal 0 0 87 := ⟨data87,rfl,rfl,sharedCharacters,corners,checked87⟩

def data88 : Proposal := ⟨0,88,282054126672043,279029131687692,285079121656395,0,0⟩
theorem checked88 : AcceptsUsing corners sharedCharacters (factor 0) data88 := by decide +kernel
def certificate88 : CheckedProposal 0 0 88 := ⟨data88,rfl,rfl,sharedCharacters,corners,checked88⟩

def data89 : Proposal := ⟨0,89,285816401563107,282881416810017,288751386316197,0,0⟩
theorem checked89 : AcceptsUsing corners sharedCharacters (factor 0) data89 := by decide +kernel
def certificate89 : CheckedProposal 0 0 89 := ⟨data89,rfl,rfl,sharedCharacters,corners,checked89⟩

def data90 : Proposal := ⟨0,90,289467399286903,286621696200937,292313102372869,0,0⟩
theorem checked90 : AcceptsUsing corners sharedCharacters (factor 0) data90 := by decide +kernel
def certificate90 : CheckedProposal 0 0 90 := ⟨data90,rfl,rfl,sharedCharacters,corners,checked90⟩

def data91 : Proposal := ⟨0,91,293007980370910,290250794479815,295765166262004,0,0⟩
theorem checked91 : AcceptsUsing corners sharedCharacters (factor 0) data91 := by decide +kernel
def certificate91 : CheckedProposal 0 0 91 := ⟨data91,rfl,rfl,sharedCharacters,corners,checked91⟩

def data92 : Proposal := ⟨0,92,296439044623407,293768397821568,299109691425247,0,0⟩
theorem checked92 : AcceptsUsing corners sharedCharacters (factor 0) data92 := by decide +kernel
def certificate92 : CheckedProposal 0 0 92 := ⟨data92,rfl,rfl,sharedCharacters,corners,checked92⟩

def data93 : Proposal := ⟨0,93,299761519065902,297175713001507,302347325130296,0,0⟩
theorem checked93 : AcceptsUsing corners sharedCharacters (factor 0) data93 := by decide +kernel
def certificate93 : CheckedProposal 0 0 93 := ⟨data93,rfl,rfl,sharedCharacters,corners,checked93⟩

def data94 : Proposal := ⟨0,94,302976347624645,300474645979257,305478049270032,0,0⟩
theorem checked94 : AcceptsUsing corners sharedCharacters (factor 0) data94 := by decide +kernel
def certificate94 : CheckedProposal 0 0 94 := ⟨data94,rfl,rfl,sharedCharacters,corners,checked94⟩

def data95 : Proposal := ⟨0,95,306084482356759,303666145424237,308502819289281,0,0⟩
theorem checked95 : AcceptsUsing corners sharedCharacters (factor 0) data95 := by decide +kernel
def certificate95 : CheckedProposal 0 0 95 := ⟨data95,rfl,rfl,sharedCharacters,corners,checked95⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 80
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate80
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 81
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate81
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 82
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate82
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 83
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate83
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 84
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate84
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 85
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate85
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 86
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate86
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 87
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate87
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 88
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate88
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 89
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate89
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 90
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate90
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 91
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate91
                        ·
                          by_cases h : k = 0 ∧ i = 0 ∧ j = 92
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate92
                          ·
                            by_cases h : k = 0 ∧ i = 0 ∧ j = 93
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate93
                            ·
                              by_cases h : k = 0 ∧ i = 0 ∧ j = 94
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate94
                              ·
                                by_cases h : k = 0 ∧ i = 0 ∧ j = 95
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

end ABG4.R42SlopeReplayLeaves.G256R000C05
