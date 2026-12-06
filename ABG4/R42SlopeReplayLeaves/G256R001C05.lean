module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R001C05

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data80 : Proposal := ⟨1,80,250254784674761,246523216245939,253986353103583,0,0⟩
theorem checked80 : AcceptsUsing corners sharedCharacters (factor 0) data80 := by decide +kernel
def certificate80 : CheckedProposal 0 1 80 := ⟨data80,rfl,rfl,sharedCharacters,corners,checked80⟩

def data81 : Proposal := ⟨1,81,254870000172219,251231417380257,258508582964181,0,0⟩
theorem checked81 : AcceptsUsing corners sharedCharacters (factor 0) data81 := by decide +kernel
def certificate81 : CheckedProposal 0 1 81 := ⟨data81,rfl,rfl,sharedCharacters,corners,checked81⟩

def data82 : Proposal := ⟨1,82,259370584666753,255825078316114,262916091017393,0,0⟩
theorem checked82 : AcceptsUsing corners sharedCharacters (factor 0) data82 := by decide +kernel
def certificate82 : CheckedProposal 0 1 82 := ⟨data82,rfl,rfl,sharedCharacters,corners,checked82⟩

def data83 : Proposal := ⟨1,83,263756471227654,260303944027555,267208998427754,0,0⟩
theorem checked83 : AcceptsUsing corners sharedCharacters (factor 0) data83 := by decide +kernel
def certificate83 : CheckedProposal 0 1 83 := ⟨data83,rfl,rfl,sharedCharacters,corners,checked83⟩

def data84 : Proposal := ⟨1,84,268027806699692,264668002923943,271387610475441,0,0⟩
theorem checked84 : AcceptsUsing corners sharedCharacters (factor 0) data84 := by decide +kernel
def certificate84 : CheckedProposal 0 1 84 := ⟨data84,rfl,rfl,sharedCharacters,corners,checked84⟩

def data85 : Proposal := ⟨1,85,272184917384629,268917449213993,275452385555265,0,0⟩
theorem checked85 : AcceptsUsing corners sharedCharacters (factor 0) data85 := by decide +kernel
def certificate85 : CheckedProposal 0 1 85 := ⟨data85,rfl,rfl,sharedCharacters,corners,checked85⟩

def data86 : Proposal := ⟨1,86,276228278660206,273052649407773,279403907912638,0,0⟩
theorem checked86 : AcceptsUsing corners sharedCharacters (factor 0) data86 := by decide +kernel
def certificate86 : CheckedProposal 0 1 86 := ⟨data86,rfl,rfl,sharedCharacters,corners,checked86⟩

def data87 : Proposal := ⟨1,87,280158488264535,277074112724203,283242863804867,0,0⟩
theorem checked87 : AcceptsUsing corners sharedCharacters (factor 0) data87 := by decide +kernel
def certificate87 : CheckedProposal 0 1 87 := ⟨data87,rfl,rfl,sharedCharacters,corners,checked87⟩

def data88 : Proposal := ⟨1,88,283976242939711,280982465115958,286970020763465,0,0⟩
theorem checked88 : AcceptsUsing corners sharedCharacters (factor 0) data88 := by decide +kernel
def certificate88 : CheckedProposal 0 1 88 := ⟨data88,rfl,rfl,sharedCharacters,corners,checked88⟩

def data89 : Proposal := ⟨1,89,287682318116310,284778426596518,290586209636101,0,0⟩
theorem checked89 : AcceptsUsing corners sharedCharacters (factor 0) data89 := by decide +kernel
def certificate89 : CheckedProposal 0 1 89 := ⟨data89,rfl,rfl,sharedCharacters,corners,checked89⟩

def data90 : Proposal := ⟨1,90,291277550323460,288462791546907,294092309100012,0,0⟩
theorem checked90 : AcceptsUsing corners sharedCharacters (factor 0) data90 := by decide +kernel
def certificate90 : CheckedProposal 0 1 90 := ⟨data90,rfl,rfl,sharedCharacters,corners,checked90⟩

def data91 : Proposal := ⟨1,91,294762822022236,292036348704274,297489295340197,0,0⟩
theorem checked91 : AcceptsUsing corners sharedCharacters (factor 0) data91 := by decide +kernel
def certificate91 : CheckedProposal 0 1 91 := ⟨data91,rfl,rfl,sharedCharacters,corners,checked91⟩

def data92 : Proposal := ⟨1,92,298139048579270,295497995494251,300780101664288,0,0⟩
theorem checked92 : AcceptsUsing corners sharedCharacters (factor 0) data92 := by decide +kernel
def certificate92 : CheckedProposal 0 1 92 := ⟨data92,rfl,rfl,sharedCharacters,corners,checked92⟩

def data93 : Proposal := ⟨1,93,301407167120043,298850795612551,303963538627534,0,0⟩
theorem checked93 : AcceptsUsing corners sharedCharacters (factor 0) data93 := by decide +kernel
def certificate93 : CheckedProposal 0 1 93 := ⟨data93,rfl,rfl,sharedCharacters,corners,checked93⟩

def data94 : Proposal := ⟨1,94,304568127025226,302095691897181,307040562153272,0,0⟩
theorem checked94 : AcceptsUsing corners sharedCharacters (factor 0) data94 := by decide +kernel
def certificate94 : CheckedProposal 0 1 94 := ⟨data94,rfl,rfl,sharedCharacters,corners,checked94⟩

def data95 : Proposal := ⟨1,95,307622881857408,305233415762075,310012347952742,0,0⟩
theorem checked95 : AcceptsUsing corners sharedCharacters (factor 0) data95 := by decide +kernel
def certificate95 : CheckedProposal 0 1 95 := ⟨data95,rfl,rfl,sharedCharacters,corners,checked95⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 1 ∧ j = 80
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate80
  ·
    by_cases h : k = 0 ∧ i = 1 ∧ j = 81
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate81
    ·
      by_cases h : k = 0 ∧ i = 1 ∧ j = 82
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate82
      ·
        by_cases h : k = 0 ∧ i = 1 ∧ j = 83
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate83
        ·
          by_cases h : k = 0 ∧ i = 1 ∧ j = 84
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate84
          ·
            by_cases h : k = 0 ∧ i = 1 ∧ j = 85
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate85
            ·
              by_cases h : k = 0 ∧ i = 1 ∧ j = 86
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate86
              ·
                by_cases h : k = 0 ∧ i = 1 ∧ j = 87
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate87
                ·
                  by_cases h : k = 0 ∧ i = 1 ∧ j = 88
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate88
                  ·
                    by_cases h : k = 0 ∧ i = 1 ∧ j = 89
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate89
                    ·
                      by_cases h : k = 0 ∧ i = 1 ∧ j = 90
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate90
                      ·
                        by_cases h : k = 0 ∧ i = 1 ∧ j = 91
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate91
                        ·
                          by_cases h : k = 0 ∧ i = 1 ∧ j = 92
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate92
                          ·
                            by_cases h : k = 0 ∧ i = 1 ∧ j = 93
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate93
                            ·
                              by_cases h : k = 0 ∧ i = 1 ∧ j = 94
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate94
                              ·
                                by_cases h : k = 0 ∧ i = 1 ∧ j = 95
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

end ABG4.R42SlopeReplayLeaves.G256R001C05
