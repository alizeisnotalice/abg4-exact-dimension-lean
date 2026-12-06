module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C04

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data64 : Proposal := ⟨12,64,198024114553763,193203382328685,202844846778840,0,0⟩
theorem checked64 : AcceptsUsing corners sharedCharacters (factor 0) data64 := by decide +kernel
def certificate64 : CheckedProposal 0 12 64 := ⟨data64,rfl,rfl,sharedCharacters,corners,checked64⟩

def data65 : Proposal := ⟨12,65,203712586212690,198967099996419,208458072428960,0,0⟩
theorem checked65 : AcceptsUsing corners sharedCharacters (factor 0) data65 := by decide +kernel
def certificate65 : CheckedProposal 0 12 65 := ⟨data65,rfl,rfl,sharedCharacters,corners,checked65⟩

def data66 : Proposal := ⟨12,66,209310206344915,204644518328361,213975894361468,0,0⟩
theorem checked66 : AcceptsUsing corners sharedCharacters (factor 0) data66 := by decide +kernel
def certificate66 : CheckedProposal 0 12 66 := ⟨data66,rfl,rfl,sharedCharacters,corners,checked66⟩

def data67 : Proposal := ⟨12,67,214811851186865,210229848860673,219393853513057,0,0⟩
theorem checked67 : AcceptsUsing corners sharedCharacters (factor 0) data67 := by decide +kernel
def certificate67 : CheckedProposal 0 12 67 := ⟨data67,rfl,rfl,sharedCharacters,corners,checked67⟩

def data68 : Proposal := ⟨12,68,220213173722615,215718117447632,224708229997598,0,0⟩
theorem checked68 : AcceptsUsing corners sharedCharacters (factor 0) data68 := by decide +kernel
def certificate68 : CheckedProposal 0 12 68 := ⟨data68,rfl,rfl,sharedCharacters,corners,checked68⟩

def data69 : Proposal := ⟨12,69,225510549130685,221105118612497,229915979648874,0,0⟩
theorem checked69 : AcceptsUsing corners sharedCharacters (factor 0) data69 := by decide +kernel
def certificate69 : CheckedProposal 0 12 69 := ⟨data69,rfl,rfl,sharedCharacters,corners,checked69⟩

def data70 : Proposal := ⟨12,70,230701013202812,226387358984710,235014667420914,0,0⟩
theorem checked70 : AcceptsUsing corners sharedCharacters (factor 0) data70 := by decide +kernel
def certificate70 : CheckedProposal 0 12 70 := ⟨data70,rfl,rfl,sharedCharacters,corners,checked70⟩

def data71 : Proposal := ⟨12,71,235782197635148,231561994553989,240002400716307,0,0⟩
theorem checked71 : AcceptsUsing corners sharedCharacters (factor 0) data71 := by decide +kernel
def certificate71 : CheckedProposal 0 12 71 := ⟨data71,rfl,rfl,sharedCharacters,corners,checked71⟩

def data72 : Proposal := ⟨12,72,240752265158399,236626765475543,244877764841256,0,0⟩
theorem checked72 : AcceptsUsing corners sharedCharacters (factor 0) data72 := by decide +kernel
def certificate72 : CheckedProposal 0 12 72 := ⟨data72,rfl,rfl,sharedCharacters,corners,checked72⟩

def data73 : Proposal := ⟨12,73,245609846646071,241579931230554,249639762061588,0,0⟩
theorem checked73 : AcceptsUsing corners sharedCharacters (factor 0) data73 := by decide +kernel
def certificate73 : CheckedProposal 0 12 73 := ⟨data73,rfl,rfl,sharedCharacters,corners,checked73⟩

def data74 : Proposal := ⟨12,74,250353981647076,246420208135561,254287755158591,0,0⟩
theorem checked74 : AcceptsUsing corners sharedCharacters (factor 0) data74 := by decide +kernel
def certificate74 : CheckedProposal 0 12 74 := ⟨data74,rfl,rfl,sharedCharacters,corners,checked74⟩

def data75 : Proposal := ⟨12,75,254984063234922,251146710524600,258821415945245,0,0⟩
theorem checked75 : AcceptsUsing corners sharedCharacters (factor 0) data75 := by decide +kernel
def certificate75 : CheckedProposal 0 12 75 := ⟨data75,rfl,rfl,sharedCharacters,corners,checked75⟩

def data76 : Proposal := ⟨12,76,259499787640506,255758896398287,263240678882726,0,0⟩
theorem checked76 : AcceptsUsing corners sharedCharacters (factor 0) data76 := by decide +kernel
def certificate76 : CheckedProposal 0 12 76 := ⟨data76,rfl,rfl,sharedCharacters,corners,checked76⟩

def data77 : Proposal := ⟨12,77,263901108822294,260256517931875,267545699712712,0,0⟩
theorem checked77 : AcceptsUsing corners sharedCharacters (factor 0) data77 := by decide +kernel
def certificate77 : CheckedProposal 0 12 77 := ⟨data77,rfl,rfl,sharedCharacters,corners,checked77⟩

def data78 : Proposal := ⟨12,78,268188197906724,264639576941070,271736818872377,0,0⟩
theorem checked78 : AcceptsUsing corners sharedCharacters (factor 0) data78 := by decide +kernel
def certificate78 : CheckedProposal 0 12 78 := ⟨data78,rfl,rfl,sharedCharacters,corners,checked78⟩

def data79 : Proposal := ⟨12,79,272361407284001,268908285200041,275814529367962,0,0⟩
theorem checked79 : AcceptsUsing corners sharedCharacters (factor 0) data79 := by decide +kernel
def certificate79 : CheckedProposal 0 12 79 := ⟨data79,rfl,rfl,sharedCharacters,corners,checked79⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 64
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate64
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 65
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate65
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 66
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate66
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 67
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate67
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 68
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate68
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 69
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate69
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 70
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate70
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 71
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate71
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 72
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate72
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 73
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate73
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 74
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate74
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 75
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate75
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 76
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate76
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 77
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate77
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 78
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate78
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 79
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

end ABG4.R42SlopeReplayLeaves.G256R012C04
