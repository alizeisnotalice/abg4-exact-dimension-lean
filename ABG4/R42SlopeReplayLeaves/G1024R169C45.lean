module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R169C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data720 : Proposal := ⟨169,720,154993011872657,154248225545375,155737798199939,0,0⟩
theorem checked720 : AcceptsUsing corners sharedCharacters (factor 2) data720 := by decide +kernel
def certificate720 : CheckedProposal 2 169 720 := ⟨data720,rfl,rfl,sharedCharacters,corners,checked720⟩

def data721 : Proposal := ⟨169,721,153744460338134,152998754104851,154490166571416,0,0⟩
theorem checked721 : AcceptsUsing corners sharedCharacters (factor 2) data721 := by decide +kernel
def certificate721 : CheckedProposal 2 169 721 := ⟨data721,rfl,rfl,sharedCharacters,corners,checked721⟩

def data722 : Proposal := ⟨169,722,152499381414014,151752816819834,153245946008194,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 169 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨169,723,151257897974439,150510535801124,152005260147753,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 169 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨169,724,150020129122516,149272029289479,150768228955552,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 169 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨169,725,148786190018843,148037411486091,149534968551595,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 169 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨169,726,147556191719653,146806792393122,148305591046184,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 169 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨169,727,146330241025332,145580277665031,147080204385633,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 169 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨169,728,145108440340018,144357968471375,145858912208662,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 169 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨169,729,143890887542922,143139961371755,144641813714089,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 169 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨169,730,142677675871960,141926348203426,143429003540494,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 169 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨169,731,141468893820228,140717215982128,142220571658329,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 169 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 169 ∧ j = 720
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate720
  ·
    by_cases h : k = 2 ∧ i = 169 ∧ j = 721
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate721
    ·
      by_cases h : k = 2 ∧ i = 169 ∧ j = 722
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate722
      ·
        by_cases h : k = 2 ∧ i = 169 ∧ j = 723
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate723
        ·
          by_cases h : k = 2 ∧ i = 169 ∧ j = 724
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate724
          ·
            by_cases h : k = 2 ∧ i = 169 ∧ j = 725
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate725
            ·
              by_cases h : k = 2 ∧ i = 169 ∧ j = 726
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate726
              ·
                by_cases h : k = 2 ∧ i = 169 ∧ j = 727
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate727
                ·
                  by_cases h : k = 2 ∧ i = 169 ∧ j = 728
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate728
                  ·
                    by_cases h : k = 2 ∧ i = 169 ∧ j = 729
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate729
                    ·
                      by_cases h : k = 2 ∧ i = 169 ∧ j = 730
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate730
                      ·
                        by_cases h : k = 2 ∧ i = 169 ∧ j = 731
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate731
                        ·
                          exact none

#print axioms checked720
#print axioms checked721
#print axioms checked722
#print axioms checked723
#print axioms checked724
#print axioms checked725
#print axioms checked726
#print axioms checked727
#print axioms checked728
#print axioms checked729
#print axioms checked730
#print axioms checked731

end ABG4.R42SlopeReplayLeaves.G1024R169C45
