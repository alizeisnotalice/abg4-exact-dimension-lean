module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R188C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data720 : Proposal := ⟨188,720,159576997261900,158803633910128,160350360613672,0,0⟩
theorem checked720 : AcceptsUsing corners sharedCharacters (factor 2) data720 := by decide +kernel
def certificate720 : CheckedProposal 2 188 720 := ⟨data720,rfl,rfl,sharedCharacters,corners,checked720⟩

def data721 : Proposal := ⟨188,721,158427784541764,157653433511842,159202135571686,0,0⟩
theorem checked721 : AcceptsUsing corners sharedCharacters (factor 2) data721 := by decide +kernel
def certificate721 : CheckedProposal 2 188 721 := ⟨data721,rfl,rfl,sharedCharacters,corners,checked721⟩

def data722 : Proposal := ⟨188,722,157281929351681,156506645497270,158057213206092,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 188 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨188,723,156139514571961,155363352076106,156915677067816,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 188 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨188,724,155000619898485,154223632204474,155777607592496,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 188 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨188,725,153865321762129,153087561506199,154643082018060,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 188 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨188,726,152733693255666,151955212201808,153512174309523,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 188 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨188,727,151605804068422,150826653045519,152384955091325,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 188 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨188,728,150481720428959,149701949270480,151261491587437,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 188 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨188,729,149361505055966,148581162542443,150141847569490,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 188 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨188,730,148245217117573,147464350922041,149026083313105,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 188 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨188,731,147132912199188,146351568835798,147914255562578,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 188 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨188,732,146024642279994,145242867055969,146806417504019,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 188 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨188,733,144920455718140,144138292689209,145702618747070,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 188 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def data734 : Proposal := ⟨188,734,143820397244661,143037889174147,144602905315175,0,0⟩
theorem checked734 : AcceptsUsing corners sharedCharacters (factor 2) data734 := by decide +kernel
def certificate734 : CheckedProposal 2 188 734 := ⟨data734,rfl,rfl,sharedCharacters,corners,checked734⟩

def data735 : Proposal := ⟨188,735,142724507966110,141941696287767,143507319644453,0,0⟩
theorem checked735 : AcceptsUsing corners sharedCharacters (factor 2) data735 := by decide +kernel
def certificate735 : CheckedProposal 2 188 735 := ⟨data735,rfl,rfl,sharedCharacters,corners,checked735⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 188 ∧ j = 720
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate720
  ·
    by_cases h : k = 2 ∧ i = 188 ∧ j = 721
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate721
    ·
      by_cases h : k = 2 ∧ i = 188 ∧ j = 722
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate722
      ·
        by_cases h : k = 2 ∧ i = 188 ∧ j = 723
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate723
        ·
          by_cases h : k = 2 ∧ i = 188 ∧ j = 724
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate724
          ·
            by_cases h : k = 2 ∧ i = 188 ∧ j = 725
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate725
            ·
              by_cases h : k = 2 ∧ i = 188 ∧ j = 726
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate726
              ·
                by_cases h : k = 2 ∧ i = 188 ∧ j = 727
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate727
                ·
                  by_cases h : k = 2 ∧ i = 188 ∧ j = 728
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate728
                  ·
                    by_cases h : k = 2 ∧ i = 188 ∧ j = 729
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate729
                    ·
                      by_cases h : k = 2 ∧ i = 188 ∧ j = 730
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate730
                      ·
                        by_cases h : k = 2 ∧ i = 188 ∧ j = 731
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate731
                        ·
                          by_cases h : k = 2 ∧ i = 188 ∧ j = 732
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate732
                          ·
                            by_cases h : k = 2 ∧ i = 188 ∧ j = 733
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate733
                            ·
                              by_cases h : k = 2 ∧ i = 188 ∧ j = 734
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate734
                              ·
                                by_cases h : k = 2 ∧ i = 188 ∧ j = 735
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

end ABG4.R42SlopeReplayLeaves.G1024R188C45
