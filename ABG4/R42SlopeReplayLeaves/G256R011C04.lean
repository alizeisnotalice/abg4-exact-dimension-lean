module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R011C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data64 : Proposal := ⟨11,64,194687244716522,189849141350047,199525348082998,0,0⟩
theorem checked64 : AcceptsUsing corners sharedCharacters (factor 0) data64 := by decide +kernel
def certificate64 : CheckedProposal 0 11 64 := ⟨data64,rfl,rfl,sharedCharacters,corners,checked64⟩

def data65 : Proposal := ⟨11,65,200425116918062,195659079912378,205191153923746,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 11 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨11,66,206075229134559,201386157781110,210764300488008,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 11 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨11,67,211632034899308,207024159069387,216239910729228,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 11 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨11,68,217090780512320,212567689656763,221613871367877,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 11 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨11,69,222447458372048,218012142022202,226882774721894,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 11 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨11,70,227698750467428,223353645948215,232043854986640,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 11 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨11,71,232841966448998,228589010320910,237094922577086,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 11 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨11,72,237874979753857,233715660289404,242034299218310,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 11 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨11,73,242796164383318,238731573094835,246860755671800,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 11 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨11,74,247604334171762,243635215012358,251573453331166,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 11 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨11,75,252298685758422,248425481108475,256171890408369,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 11 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨11,76,256878745979279,253101638912802,260655853045755,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 11 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨11,77,261344324021484,257663276632555,265025371410413,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 11 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨11,78,265695468410066,262110256184994,269280680635139,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 11 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨11,79,269932428707222,266442671068972,273422186345472,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 11 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 11 ∧ j = 64
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate64
  ·
    by_cases h : k = 0 ∧ i = 11 ∧ j = 65
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate65
    ·
      by_cases h : k = 0 ∧ i = 11 ∧ j = 66
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate66
      ·
        by_cases h : k = 0 ∧ i = 11 ∧ j = 67
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate67
        ·
          by_cases h : k = 0 ∧ i = 11 ∧ j = 68
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate68
          ·
            by_cases h : k = 0 ∧ i = 11 ∧ j = 69
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate69
            ·
              by_cases h : k = 0 ∧ i = 11 ∧ j = 70
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate70
              ·
                by_cases h : k = 0 ∧ i = 11 ∧ j = 71
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate71
                ·
                  by_cases h : k = 0 ∧ i = 11 ∧ j = 72
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate72
                  ·
                    by_cases h : k = 0 ∧ i = 11 ∧ j = 73
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate73
                    ·
                      by_cases h : k = 0 ∧ i = 11 ∧ j = 74
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate74
                      ·
                        by_cases h : k = 0 ∧ i = 11 ∧ j = 75
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate75
                        ·
                          by_cases h : k = 0 ∧ i = 11 ∧ j = 76
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate76
                          ·
                            by_cases h : k = 0 ∧ i = 11 ∧ j = 77
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate77
                            ·
                              by_cases h : k = 0 ∧ i = 11 ∧ j = 78
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate78
                              ·
                                by_cases h : k = 0 ∧ i = 11 ∧ j = 79
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate79
                                ·
                                  exact none

#print axioms checked64
#print axioms checked65
#print axioms checked66
#print axioms checked67
#print axioms checked68
#print axioms checked69
#print axioms checked70
#print axioms checked71
#print axioms checked72
#print axioms checked73
#print axioms checked74
#print axioms checked75
#print axioms checked76
#print axioms checked77
#print axioms checked78
#print axioms checked79

end ABG4.R42SlopeReplayLeaves.G256R011C04
