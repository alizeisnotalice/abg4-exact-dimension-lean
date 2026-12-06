module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R174C45

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data720 : Proposal := ⟨174,720,155909879766935,155156180179306,156663579354564,0,0⟩
theorem checked720 : AcceptsUsing corners sharedCharacters (factor 2) data720 := by decide +kernel
def certificate720 : CheckedProposal 2 174 720 := ⟨data720,rfl,rfl,sharedCharacters,corners,checked720⟩

def data721 : Proposal := ⟨174,721,154687331683902,153932699095685,155441964272119,0,0⟩
theorem checked721 : AcceptsUsing corners sharedCharacters (factor 2) data721 := by decide +kernel
def certificate721 : CheckedProposal 2 174 721 := ⟨data721,rfl,rfl,sharedCharacters,corners,checked721⟩

def data722 : Proposal := ⟨174,722,153468279256214,152712773722895,154223784789533,0,0⟩
theorem checked722 : AcceptsUsing corners sharedCharacters (factor 2) data722 := by decide +kernel
def certificate722 : CheckedProposal 2 174 722 := ⟨data722,rfl,rfl,sharedCharacters,corners,checked722⟩

def data723 : Proposal := ⟨174,723,152252834213281,151496515034564,153009153391998,0,0⟩
theorem checked723 : AcceptsUsing corners sharedCharacters (factor 2) data723 := by decide +kernel
def certificate723 : CheckedProposal 2 174 723 := ⟨data723,rfl,rfl,sharedCharacters,corners,checked723⟩

def data724 : Proposal := ⟨174,724,151041104596796,150284030225343,151798178968250,0,0⟩
theorem checked724 : AcceptsUsing corners sharedCharacters (factor 2) data724 := by decide +kernel
def certificate724 : CheckedProposal 2 174 724 := ⟨data724,rfl,rfl,sharedCharacters,corners,checked724⟩

def data725 : Proposal := ⟨174,725,149833194616240,149075422568419,150590966664060,0,0⟩
theorem checked725 : AcceptsUsing corners sharedCharacters (factor 2) data725 := by decide +kernel
def certificate725 : CheckedProposal 2 174 725 := ⟨data725,rfl,rfl,sharedCharacters,corners,checked725⟩

def data726 : Proposal := ⟨174,726,148629204513702,147870791282738,149387617744667,0,0⟩
theorem checked726 : AcceptsUsing corners sharedCharacters (factor 2) data726 := by decide +kernel
def certificate726 : CheckedProposal 2 174 726 := ⟨data726,rfl,rfl,sharedCharacters,corners,checked726⟩

def data727 : Proposal := ⟨174,727,147429230438639,146670231410515,148188229466762,0,0⟩
theorem checked727 : AcceptsUsing corners sharedCharacters (factor 2) data727 := by decide +kernel
def certificate727 : CheckedProposal 2 174 727 := ⟨data727,rfl,rfl,sharedCharacters,corners,checked727⟩

def data728 : Proposal := ⟨174,728,146233364333099,145473833705591,146992894960606,0,0⟩
theorem checked728 : AcceptsUsing corners sharedCharacters (factor 2) data728 := by decide +kernel
def certificate728 : CheckedProposal 2 174 728 := ⟨data728,rfl,rfl,sharedCharacters,corners,checked728⟩

def data729 : Proposal := ⟨174,729,145041693827946,144281684533108,145801703122785,0,0⟩
theorem checked729 : AcceptsUsing corners sharedCharacters (factor 2) data729 := by decide +kernel
def certificate729 : CheckedProposal 2 174 729 := ⟨data729,rfl,rfl,sharedCharacters,corners,checked729⟩

def data730 : Proposal := ⟨174,730,143854302150513,143093865780955,144614738520070,0,0⟩
theorem checked730 : AcceptsUsing corners sharedCharacters (factor 2) data730 := by decide +kernel
def certificate730 : CheckedProposal 2 174 730 := ⟨data730,rfl,rfl,sharedCharacters,corners,checked730⟩

def data731 : Proposal := ⟨174,731,142671268044075,141910454783339,143432081304812,0,0⟩
theorem checked731 : AcceptsUsing corners sharedCharacters (factor 2) data731 := by decide +kernel
def certificate731 : CheckedProposal 2 174 731 := ⟨data731,rfl,rfl,sharedCharacters,corners,checked731⟩

def data732 : Proposal := ⟨174,732,141492665699496,140731524256801,142253807142191,0,0⟩
theorem checked732 : AcceptsUsing corners sharedCharacters (factor 2) data732 := by decide +kernel
def certificate732 : CheckedProposal 2 174 732 := ⟨data732,rfl,rfl,sharedCharacters,corners,checked732⟩

def data733 : Proposal := ⟨174,733,140318564699274,139557142248919,141079987149630,0,0⟩
theorem checked733 : AcceptsUsing corners sharedCharacters (factor 2) data733 := by decide +kernel
def certificate733 : CheckedProposal 2 174 733 := ⟨data733,rfl,rfl,sharedCharacters,corners,checked733⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 174 ∧ j = 720
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate720
  ·
    by_cases h : k = 2 ∧ i = 174 ∧ j = 721
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate721
    ·
      by_cases h : k = 2 ∧ i = 174 ∧ j = 722
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate722
      ·
        by_cases h : k = 2 ∧ i = 174 ∧ j = 723
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate723
        ·
          by_cases h : k = 2 ∧ i = 174 ∧ j = 724
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate724
          ·
            by_cases h : k = 2 ∧ i = 174 ∧ j = 725
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate725
            ·
              by_cases h : k = 2 ∧ i = 174 ∧ j = 726
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate726
              ·
                by_cases h : k = 2 ∧ i = 174 ∧ j = 727
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate727
                ·
                  by_cases h : k = 2 ∧ i = 174 ∧ j = 728
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate728
                  ·
                    by_cases h : k = 2 ∧ i = 174 ∧ j = 729
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate729
                    ·
                      by_cases h : k = 2 ∧ i = 174 ∧ j = 730
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate730
                      ·
                        by_cases h : k = 2 ∧ i = 174 ∧ j = 731
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate731
                        ·
                          by_cases h : k = 2 ∧ i = 174 ∧ j = 732
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate732
                          ·
                            by_cases h : k = 2 ∧ i = 174 ∧ j = 733
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate733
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

end ABG4.R42SlopeReplayLeaves.G1024R174C45
