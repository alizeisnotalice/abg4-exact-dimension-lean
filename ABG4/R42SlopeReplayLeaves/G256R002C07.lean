module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C07

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data112 : Proposal := ⟨2,112,344846653521876,343788561677436,345904745366316,0,0⟩
theorem checked112 : AcceptsUsing corners sharedCharacters (factor 0) data112 := by decide +kernel
def certificate112 : CheckedProposal 0 2 112 := ⟨data112,rfl,rfl,sharedCharacters,corners,checked112⟩

def data113 : Proposal := ⟨2,113,346085782440719,345099957712279,347071607169160,0,0⟩
theorem checked113 : AcceptsUsing corners sharedCharacters (factor 0) data113 := by decide +kernel
def certificate113 : CheckedProposal 0 2 113 := ⟨data113,rfl,rfl,sharedCharacters,corners,checked113⟩

def data114 : Proposal := ⟨2,114,347232984124357,346319086720833,348146881527881,0,0⟩
theorem checked114 : AcceptsUsing corners sharedCharacters (factor 0) data114 := by decide +kernel
def certificate114 : CheckedProposal 0 2 114 := ⟨data114,rfl,rfl,sharedCharacters,corners,checked114⟩

def data115 : Proposal := ⟨2,115,348288670096790,347446413912595,349130926280985,0,0⟩
theorem checked115 : AcceptsUsing corners sharedCharacters (factor 0) data115 := by decide +kernel
def certificate115 : CheckedProposal 0 2 115 := ⟨data115,rfl,rfl,sharedCharacters,corners,checked115⟩

def data116 : Proposal := ⟨2,116,349253218896334,348482343367080,350024094425588,0,0⟩
theorem checked116 : AcceptsUsing corners sharedCharacters (factor 0) data116 := by decide +kernel
def certificate116 : CheckedProposal 0 2 116 := ⟨data116,rfl,rfl,sharedCharacters,corners,checked116⟩

def data117 : Proposal := ⟨2,117,350126976206847,349427246236087,350826706177607,0,0⟩
theorem checked117 : AcceptsUsing corners sharedCharacters (factor 0) data117 := by decide +kernel
def certificate117 : CheckedProposal 0 2 117 := ⟨data117,rfl,rfl,sharedCharacters,corners,checked117⟩

def data118 : Proposal := ⟨2,118,350910254997030,350281460878493,351539049115566,0,0⟩
theorem checked118 : AcceptsUsing corners sharedCharacters (factor 0) data118 := by decide +kernel
def certificate118 : CheckedProposal 0 2 118 := ⟨data118,rfl,rfl,sharedCharacters,corners,checked118⟩

def data119 : Proposal := ⟨2,119,351603335661938,351045293001542,352161378322333,0,0⟩
theorem checked119 : AcceptsUsing corners sharedCharacters (factor 0) data119 := by decide +kernel
def certificate119 : CheckedProposal 0 2 119 := ⟨data119,rfl,rfl,sharedCharacters,corners,checked119⟩

def data120 : Proposal := ⟨2,120,352206466161713,351719015802980,352693916520446,0,0⟩
theorem checked120 : AcceptsUsing corners sharedCharacters (factor 0) data120 := by decide +kernel
def certificate120 : CheckedProposal 0 2 120 := ⟨data120,rfl,rfl,sharedCharacters,corners,checked120⟩

def data121 : Proposal := ⟨2,121,352719862153371,352302870109294,353136854197449,0,0⟩
theorem checked121 : AcceptsUsing corners sharedCharacters (factor 0) data121 := by decide +kernel
def certificate121 : CheckedProposal 0 2 121 := ⟨data121,rfl,rfl,sharedCharacters,corners,checked121⟩

def data122 : Proposal := ⟨2,122,353143707112155,352797064506058,353490349718253,0,0⟩
theorem checked122 : AcceptsUsing corners sharedCharacters (factor 0) data122 := by decide +kernel
def certificate122 : CheckedProposal 0 2 122 := ⟨data122,rfl,rfl,sharedCharacters,corners,checked122⟩

def data123 : Proposal := ⟨2,123,353478152439586,353201775457076,353754529422096,0,0⟩
theorem checked123 : AcceptsUsing corners sharedCharacters (factor 0) data123 := by decide +kernel
def certificate123 : CheckedProposal 0 2 123 := ⟨data123,rfl,rfl,sharedCharacters,corners,checked123⟩

def data124 : Proposal := ⟨2,124,353723317555879,353517147409586,353929487702173,0,0⟩
theorem checked124 : AcceptsUsing corners sharedCharacters (factor 0) data124 := by decide +kernel
def certificate124 : CheckedProposal 0 2 124 := ⟨data124,rfl,rfl,sharedCharacters,corners,checked124⟩

def data125 : Proposal := ⟨2,125,353879289974875,353743292883325,354015287066425,0,0⟩
theorem checked125 : AcceptsUsing corners sharedCharacters (factor 0) data125 := by decide +kernel
def certificate125 : CheckedProposal 0 2 125 := ⟨data125,rfl,rfl,sharedCharacters,corners,checked125⟩

def data126 : Proposal := ⟨2,126,353946125360071,353880292541704,354011958178438,0,0⟩
theorem checked126 : AcceptsUsing corners sharedCharacters (factor 0) data126 := by decide +kernel
def certificate126 : CheckedProposal 0 2 126 := ⟨data126,rfl,rfl,sharedCharacters,corners,checked126⟩

def data127 : Proposal := ⟨2,127,353923847560756,353858019132672,353989675988840,0,0⟩
theorem checked127 : AcceptsUsing corners sharedCharacters (factor 0) data127 := by decide +kernel
def certificate127 : CheckedProposal 0 2 127 := ⟨data127,rfl,rfl,sharedCharacters,corners,checked127⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 112
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate112
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 113
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate113
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 114
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate114
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 115
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate115
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 116
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate116
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 117
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate117
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 118
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate118
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 119
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate119
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 120
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate120
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 121
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate121
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 122
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate122
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 123
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate123
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 124
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate124
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 125
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate125
                            ·
                              by_cases h : k = 0 ∧ i = 2 ∧ j = 126
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate126
                              ·
                                by_cases h : k = 0 ∧ i = 2 ∧ j = 127
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate127
                                ·
                                  exact none

#print axioms checked112
#print axioms checked113
#print axioms checked114
#print axioms checked115
#print axioms checked116
#print axioms checked117
#print axioms checked118
#print axioms checked119
#print axioms checked120
#print axioms checked121
#print axioms checked122
#print axioms checked123
#print axioms checked124
#print axioms checked125
#print axioms checked126
#print axioms checked127

end ABG4.R42SlopeReplayLeaves.G256R002C07
