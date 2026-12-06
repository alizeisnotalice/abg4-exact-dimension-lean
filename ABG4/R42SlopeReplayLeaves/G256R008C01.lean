module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C01

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data16 : Proposal := ⟨8,16,4658390758881,4438432664860,4878348852902,0,0⟩
theorem checked16 : AcceptsUsing corners sharedCharacters (factor 0) data16 := by decide +kernel
def certificate16 : CheckedProposal 0 8 16 := ⟨data16,rfl,rfl,sharedCharacters,corners,checked16⟩

def data17 : Proposal := ⟨8,17,4470321788470,4235347873945,4705295702995,0,0⟩
theorem checked17 : AcceptsUsing corners sharedCharacters (factor 0) data17 := by decide +kernel
def certificate17 : CheckedProposal 0 8 17 := ⟨data17,rfl,rfl,sharedCharacters,corners,checked17⟩

def data18 : Proposal := ⟨8,18,4265787683202,4021714212015,4509861154388,0,0⟩
theorem checked18 : AcceptsUsing corners sharedCharacters (factor 0) data18 := by decide +kernel
def certificate18 : CheckedProposal 0 8 18 := ⟨data18,rfl,rfl,sharedCharacters,corners,checked18⟩

def data19 : Proposal := ⟨8,19,4053195286786,3802425333904,4303965239669,0,0⟩
theorem checked19 : AcceptsUsing corners sharedCharacters (factor 0) data19 := by decide +kernel
def certificate19 : CheckedProposal 0 8 19 := ⟨data19,rfl,rfl,sharedCharacters,corners,checked19⟩

def data20 : Proposal := ⟨8,20,3843488912639,3595441978224,4091535847054,0,0⟩
theorem checked20 : AcceptsUsing corners sharedCharacters (factor 0) data20 := by decide +kernel
def certificate20 : CheckedProposal 0 8 20 := ⟨data20,rfl,rfl,sharedCharacters,corners,checked20⟩

def data21 : Proposal := ⟨8,21,3650588120137,3418232595132,3882943645142,0,0⟩
theorem checked21 : AcceptsUsing corners sharedCharacters (factor 0) data21 := by decide +kernel
def certificate21 : CheckedProposal 0 8 21 := ⟨data21,rfl,rfl,sharedCharacters,corners,checked21⟩

def data22 : Proposal := ⟨8,22,3491891661645,3291341636509,3692441686780,0,0⟩
theorem checked22 : AcceptsUsing corners sharedCharacters (factor 0) data22 := by decide +kernel
def certificate22 : CheckedProposal 0 8 22 := ⟨data22,rfl,rfl,sharedCharacters,corners,checked22⟩

def data23 : Proposal := ⟨8,23,3388835209967,3239847798440,3537822621494,0,0⟩
theorem checked23 : AcceptsUsing corners sharedCharacters (factor 0) data23 := by decide +kernel
def certificate23 : CheckedProposal 0 8 23 := ⟨data23,rfl,rfl,sharedCharacters,corners,checked23⟩

def data24 : Proposal := ⟨8,24,3367469354713,3245101381319,3489837328107,0,0⟩
theorem checked24 : AcceptsUsing corners sharedCharacters (factor 0) data24 := by decide +kernel
def certificate24 : CheckedProposal 0 8 24 := ⟨data24,rfl,rfl,sharedCharacters,corners,checked24⟩

def data25 : Proposal := ⟨8,25,3458989686534,3208956177741,3709023195327,0,0⟩
theorem checked25 : AcceptsUsing corners sharedCharacters (factor 0) data25 := by decide +kernel
def certificate25 : CheckedProposal 0 8 25 := ⟨data25,rfl,rfl,sharedCharacters,corners,checked25⟩

def data26 : Proposal := ⟨8,26,3700098577823,3287697888722,4112499266924,0,0⟩
theorem checked26 : AcceptsUsing corners sharedCharacters (factor 0) data26 := by decide +kernel
def certificate26 : CheckedProposal 0 8 26 := ⟨data26,rfl,rfl,sharedCharacters,corners,checked26⟩

def data27 : Proposal := ⟨8,27,4133008200224,3519503095741,4746513304706,0,0⟩
theorem checked27 : AcceptsUsing corners sharedCharacters (factor 0) data27 := by decide +kernel
def certificate27 : CheckedProposal 0 8 27 := ⟨data27,rfl,rfl,sharedCharacters,corners,checked27⟩

def data28 : Proposal := ⟨8,28,4804816702898,3948536718495,5661096687301,0,0⟩
theorem checked28 : AcceptsUsing corners sharedCharacters (factor 0) data28 := by decide +kernel
def certificate28 : CheckedProposal 0 8 28 := ⟨data28,rfl,rfl,sharedCharacters,corners,checked28⟩

def data29 : Proposal := ⟨8,29,5765935897389,4624344158020,6907527636758,0,0⟩
theorem checked29 : AcceptsUsing corners sharedCharacters (factor 0) data29 := by decide +kernel
def certificate29 : CheckedProposal 0 8 29 := ⟨data29,rfl,rfl,sharedCharacters,corners,checked29⟩

def data30 : Proposal := ⟨8,30,7067281172983,5600153178935,8534409167030,0,0⟩
theorem checked30 : AcceptsUsing corners sharedCharacters (factor 0) data30 := by decide +kernel
def certificate30 : CheckedProposal 0 8 30 := ⟨data30,rfl,rfl,sharedCharacters,corners,checked30⟩

def data31 : Proposal := ⟨8,31,8756136173325,6929708383163,10582563963487,0,0⟩
theorem checked31 : AcceptsUsing corners sharedCharacters (factor 0) data31 := by decide +kernel
def certificate31 : CheckedProposal 0 8 31 := ⟨data31,rfl,rfl,sharedCharacters,corners,checked31⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 16
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate16
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 17
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate17
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 18
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate18
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 19
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate19
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 20
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate20
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 21
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate21
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 22
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate22
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 23
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate23
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 24
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate24
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 25
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate25
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 26
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate26
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 27
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate27
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 28
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate28
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 29
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate29
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 30
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate30
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 31
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate31
                                ·
                                  exact none

#print axioms checked16
#print axioms checked17
#print axioms checked18
#print axioms checked19
#print axioms checked20
#print axioms checked21
#print axioms checked22
#print axioms checked23
#print axioms checked24
#print axioms checked25
#print axioms checked26
#print axioms checked27
#print axioms checked28
#print axioms checked29
#print axioms checked30
#print axioms checked31

end ABG4.R42SlopeReplayLeaves.G256R008C01
