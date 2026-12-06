module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R192C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data720 : Proposal := ⟨192,720,160900994888330,160123520404744,161678469371915,0,0⟩
theorem checked720 : AcceptsUsing corners sharedCharacters (factor 2) data720 := by decide +kernel
def certificate720 : CheckedProposal 2 192 720 := ⟨data720,rfl,rfl,sharedCharacters,corners,checked720⟩

def data721 : Proposal := ⟨192,721,159772552416467,158994070155931,160551034677003,0,0⟩
theorem checked721 : AcceptsUsing corners sharedCharacters (factor 2) data721 := by decide +kernel
def certificate721 : CheckedProposal 2 192 721 := ⟨data721,rfl,rfl,sharedCharacters,corners,checked721⟩

def data722 : Proposal := ⟨192,722,158647382563046,157867945670377,159426819455715,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 192 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨192,723,157525560864628,156745221851412,158305899877844,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 192 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨192,724,156407159865106,155625970546637,157188349183575,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 192 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨192,725,155292249049697,154510260483660,156074237615733,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 192 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨192,726,154180894785752,153398157212872,154963632358631,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 192 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨192,727,153073160270609,152289723057450,153856597483769,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 192 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨192,728,151969105486683,151185017070810,152753193902555,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 192 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨192,729,150868787163940,150084095001629,151653479326250,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 192 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨192,730,149772258749906,148987009266555,150557508233256,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 192 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨192,731,148679570387279,147893808930711,149465331843847,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 192 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨192,732,147590768899229,146804539696014,148376998102445,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 192 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨192,733,146505897782401,145719243897338,147292551667464,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 192 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨192,734,145424997207621,144637960506504,146212033908738,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 192 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨192,735,144348104028278,143560725144042,145135482912515,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 192 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 192 ∧ j = 720
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate720
  ·
    by_cases h : k = 2 ∧ i = 192 ∧ j = 721
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate721
    ·
      by_cases h : k = 2 ∧ i = 192 ∧ j = 722
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate722
      ·
        by_cases h : k = 2 ∧ i = 192 ∧ j = 723
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate723
        ·
          by_cases h : k = 2 ∧ i = 192 ∧ j = 724
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate724
          ·
            by_cases h : k = 2 ∧ i = 192 ∧ j = 725
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate725
            ·
              by_cases h : k = 2 ∧ i = 192 ∧ j = 726
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate726
              ·
                by_cases h : k = 2 ∧ i = 192 ∧ j = 727
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate727
                ·
                  by_cases h : k = 2 ∧ i = 192 ∧ j = 728
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate728
                  ·
                    by_cases h : k = 2 ∧ i = 192 ∧ j = 729
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate729
                    ·
                      by_cases h : k = 2 ∧ i = 192 ∧ j = 730
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate730
                      ·
                        by_cases h : k = 2 ∧ i = 192 ∧ j = 731
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate731
                        ·
                          by_cases h : k = 2 ∧ i = 192 ∧ j = 732
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate732
                          ·
                            by_cases h : k = 2 ∧ i = 192 ∧ j = 733
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate733
                            ·
                              by_cases h : k = 2 ∧ i = 192 ∧ j = 734
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate734
                              ·
                                by_cases h : k = 2 ∧ i = 192 ∧ j = 735
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate735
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
#print axioms checked732
#print axioms checked733
#print axioms checked734
#print axioms checked735

end ABG4.R42SlopeReplayLeaves.G1024R192C45
