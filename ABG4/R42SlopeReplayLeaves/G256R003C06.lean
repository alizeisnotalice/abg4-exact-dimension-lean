module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R003C06

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data96 : Proposal := ⟨3,96,313534110616257,311284203340824,315784017891689,0,0⟩
theorem checked96 : AcceptsUsing corners sharedCharacters (factor 0) data96 := by decide +kernel
def certificate96 : CheckedProposal 0 3 96 := ⟨data96,rfl,rfl,sharedCharacters,corners,checked96⟩

def data97 : Proposal := ⟨3,97,316274145341808,314104815705566,318443474978050,0,0⟩
theorem checked97 : AcceptsUsing corners sharedCharacters (factor 0) data97 := by decide +kernel
def certificate97 : CheckedProposal 0 3 97 := ⟨data97,rfl,rfl,sharedCharacters,corners,checked97⟩

def data98 : Proposal := ⟨3,98,318911773633275,316822332788370,321001214478180,0,0⟩
theorem checked98 : AcceptsUsing corners sharedCharacters (factor 0) data98 := by decide +kernel
def certificate98 : CheckedProposal 0 3 98 := ⟨data98,rfl,rfl,sharedCharacters,corners,checked98⟩

def data99 : Proposal := ⟨3,99,321447887089936,319437662887933,323458111291939,0,0⟩
theorem checked99 : AcceptsUsing corners sharedCharacters (factor 0) data99 := by decide +kernel
def certificate99 : CheckedProposal 0 3 99 := ⟨data99,rfl,rfl,sharedCharacters,corners,checked99⟩

def data100 : Proposal := ⟨3,100,323883353750782,321951692735689,325815014765876,0,0⟩
theorem checked100 : AcceptsUsing corners sharedCharacters (factor 0) data100 := by decide +kernel
def certificate100 : CheckedProposal 0 3 100 := ⟨data100,rfl,rfl,sharedCharacters,corners,checked100⟩

def data101 : Proposal := ⟨3,101,326219015844731,324365284887909,328072746801552,0,0⟩
theorem checked101 : AcceptsUsing corners sharedCharacters (factor 0) data101 := by decide +kernel
def certificate101 : CheckedProposal 0 3 101 := ⟨data101,rfl,rfl,sharedCharacters,corners,checked101⟩

def data102 : Proposal := ⟨3,102,328455687962346,326679275592665,330232100332026,0,0⟩
theorem checked102 : AcceptsUsing corners sharedCharacters (factor 0) data102 := by decide +kernel
def certificate102 : CheckedProposal 0 3 102 := ⟨data102,rfl,rfl,sharedCharacters,corners,checked102⟩

def data103 : Proposal := ⟨3,103,330594155585159,328894473060535,332293838109784,0,0⟩
theorem checked103 : AcceptsUsing corners sharedCharacters (factor 0) data103 := by decide +kernel
def certificate103 : CheckedProposal 0 3 103 := ⟨data103,rfl,rfl,sharedCharacters,corners,checked103⟩

def data104 : Proposal := ⟨3,104,332635173917395,331011656077611,334258691757179,0,0⟩
theorem checked104 : AcceptsUsing corners sharedCharacters (factor 0) data104 := by decide +kernel
def certificate104 : CheckedProposal 0 3 104 := ⟨data104,rfl,rfl,sharedCharacters,corners,checked104⟩

def data105 : Proposal := ⟨3,105,334579466972490,333031572907747,336127361037232,0,0⟩
theorem checked105 : AcceptsUsing corners sharedCharacters (factor 0) data105 := by decide +kernel
def certificate105 : CheckedProposal 0 3 105 := ⟨data105,rfl,rfl,sharedCharacters,corners,checked105⟩

def data106 : Proposal := ⟨3,106,336427726873392,334954940438277,337900513308506,0,0⟩
theorem checked106 : AcceptsUsing corners sharedCharacters (factor 0) data106 := by decide +kernel
def certificate106 : CheckedProposal 0 3 106 := ⟨data106,rfl,rfl,sharedCharacters,corners,checked106⟩

def data107 : Proposal := ⟨3,107,338180613331339,336782443529805,339578783132872,0,0⟩
theorem checked107 : AcceptsUsing corners sharedCharacters (factor 0) data107 := by decide +kernel
def certificate107 : CheckedProposal 0 3 107 := ⟨data107,rfl,rfl,sharedCharacters,corners,checked107⟩

def data108 : Proposal := ⟨3,108,339838753272751,338514734536136,341162772009366,0,0⟩
theorem checked108 : AcceptsUsing corners sharedCharacters (factor 0) data108 := by decide +kernel
def certificate108 : CheckedProposal 0 3 108 := ⟨data108,rfl,rfl,sharedCharacters,corners,checked108⟩

def data109 : Proposal := ⟨3,109,341402740588147,340152432965191,342653048211103,0,0⟩
theorem checked109 : AcceptsUsing corners sharedCharacters (factor 0) data109 := by decide +kernel
def certificate109 : CheckedProposal 0 3 109 := ⟨data109,rfl,rfl,sharedCharacters,corners,checked109⟩

def data110 : Proposal := ⟨3,110,342873135980692,341696125255840,344050146705544,0,0⟩
theorem checked110 : AcceptsUsing corners sharedCharacters (factor 0) data110 := by decide +kernel
def certificate110 : CheckedProposal 0 3 110 := ⟨data110,rfl,rfl,sharedCharacters,corners,checked110⟩

def data111 : Proposal := ⟨3,111,344250466895147,343146364649133,345354569141162,0,0⟩
theorem checked111 : AcceptsUsing corners sharedCharacters (factor 0) data111 := by decide +kernel
def certificate111 : CheckedProposal 0 3 111 := ⟨data111,rfl,rfl,sharedCharacters,corners,checked111⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 3 ∧ j = 96
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate96
  ·
    by_cases h : k = 0 ∧ i = 3 ∧ j = 97
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate97
    ·
      by_cases h : k = 0 ∧ i = 3 ∧ j = 98
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate98
      ·
        by_cases h : k = 0 ∧ i = 3 ∧ j = 99
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate99
        ·
          by_cases h : k = 0 ∧ i = 3 ∧ j = 100
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate100
          ·
            by_cases h : k = 0 ∧ i = 3 ∧ j = 101
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate101
            ·
              by_cases h : k = 0 ∧ i = 3 ∧ j = 102
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate102
              ·
                by_cases h : k = 0 ∧ i = 3 ∧ j = 103
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate103
                ·
                  by_cases h : k = 0 ∧ i = 3 ∧ j = 104
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate104
                  ·
                    by_cases h : k = 0 ∧ i = 3 ∧ j = 105
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate105
                    ·
                      by_cases h : k = 0 ∧ i = 3 ∧ j = 106
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate106
                      ·
                        by_cases h : k = 0 ∧ i = 3 ∧ j = 107
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate107
                        ·
                          by_cases h : k = 0 ∧ i = 3 ∧ j = 108
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate108
                          ·
                            by_cases h : k = 0 ∧ i = 3 ∧ j = 109
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate109
                            ·
                              by_cases h : k = 0 ∧ i = 3 ∧ j = 110
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate110
                              ·
                                by_cases h : k = 0 ∧ i = 3 ∧ j = 111
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate111
                                ·
                                  exact none

#print axioms checked96
#print axioms checked97
#print axioms checked98
#print axioms checked99
#print axioms checked100
#print axioms checked101
#print axioms checked102
#print axioms checked103
#print axioms checked104
#print axioms checked105
#print axioms checked106
#print axioms checked107
#print axioms checked108
#print axioms checked109
#print axioms checked110
#print axioms checked111

end ABG4.R42SlopeReplayLeaves.G256R003C06
