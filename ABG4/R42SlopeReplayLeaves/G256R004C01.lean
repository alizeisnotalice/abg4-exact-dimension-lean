module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C01

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data16 : Proposal := ⟨4,16,5073940764857,4933984530918,5213896998796,0,0⟩
theorem checked16 : AcceptsUsing corners sharedCharacters (factor 0) data16 := by decide +kernel
def certificate16 : CheckedProposal 0 4 16 := ⟨data16,rfl,rfl,sharedCharacters,corners,checked16⟩

def data17 : Proposal := ⟨4,17,4960235043005,4791927614437,5128542471574,0,0⟩
theorem checked17 : AcceptsUsing corners sharedCharacters (factor 0) data17 := by decide +kernel
def certificate17 : CheckedProposal 0 4 17 := ⟨data17,rfl,rfl,sharedCharacters,corners,checked17⟩

def data18 : Proposal := ⟨4,18,4814119640678,4620694177344,5007545104011,0,0⟩
theorem checked18 : AcceptsUsing corners sharedCharacters (factor 0) data18 := by decide +kernel
def certificate18 : CheckedProposal 0 4 18 := ⟨data18,rfl,rfl,sharedCharacters,corners,checked18⟩

def data19 : Proposal := ⟨4,19,4639286945457,4425377925869,4853195965046,0,0⟩
theorem checked19 : AcceptsUsing corners sharedCharacters (factor 0) data19 := by decide +kernel
def certificate19 : CheckedProposal 0 4 19 := ⟨data19,rfl,rfl,sharedCharacters,corners,checked19⟩

def data20 : Proposal := ⟨4,20,4441208403081,4213066462117,4669350344046,0,0⟩
theorem checked20 : AcceptsUsing corners sharedCharacters (factor 0) data20 := by decide +kernel
def certificate20 : CheckedProposal 0 4 20 := ⟨data20,rfl,rfl,sharedCharacters,corners,checked20⟩

def data21 : Proposal := ⟨4,21,4227424190723,3990835045360,4464013336086,0,0⟩
theorem checked21 : AcceptsUsing corners sharedCharacters (factor 0) data21 := by decide +kernel
def certificate21 : CheckedProposal 0 4 21 := ⟨data21,rfl,rfl,sharedCharacters,corners,checked21⟩

def data22 : Proposal := ⟨4,22,4007895487770,3766540621291,4249250354249,0,0⟩
theorem checked22 : AcceptsUsing corners sharedCharacters (factor 0) data22 := by decide +kernel
def certificate22 : CheckedProposal 0 4 22 := ⟨data22,rfl,rfl,sharedCharacters,corners,checked22⟩

def data23 : Proposal := ⟨4,23,3795427732225,3559966861610,4030888602840,0,0⟩
theorem checked23 : AcceptsUsing corners sharedCharacters (factor 0) data23 := by decide +kernel
def certificate23 : CheckedProposal 0 4 23 := ⟨data23,rfl,rfl,sharedCharacters,corners,checked23⟩

def data24 : Proposal := ⟨4,24,3606169209118,3390729215603,3821609202633,0,0⟩
theorem checked24 : AcceptsUsing corners sharedCharacters (factor 0) data24 := by decide +kernel
def certificate24 : CheckedProposal 0 4 24 := ⟨data24,rfl,rfl,sharedCharacters,corners,checked24⟩

def data25 : Proposal := ⟨4,25,3460180527338,3282304617153,3638056437523,0,0⟩
theorem checked25 : AcceptsUsing corners sharedCharacters (factor 0) data25 := by decide +kernel
def certificate25 : CheckedProposal 0 4 25 := ⟨data25,rfl,rfl,sharedCharacters,corners,checked25⟩

def data26 : Proposal := ⟨4,26,3382053758428,3263236124540,3500871392316,0,0⟩
theorem checked26 : AcceptsUsing corners sharedCharacters (factor 0) data26 := by decide +kernel
def certificate26 : CheckedProposal 0 4 26 := ⟨data26,rfl,rfl,sharedCharacters,corners,checked26⟩

def data27 : Proposal := ⟨4,27,3401530725987,3236541881640,3566519570335,0,0⟩
theorem checked27 : AcceptsUsing corners sharedCharacters (factor 0) data27 := by decide +kernel
def certificate27 : CheckedProposal 0 4 27 := ⟨data27,rfl,rfl,sharedCharacters,corners,checked27⟩

def data28 : Proposal := ⟨4,28,3554022905899,3249146664043,3858899147755,0,0⟩
theorem checked28 : AcceptsUsing corners sharedCharacters (factor 0) data28 := by decide +kernel
def certificate28 : CheckedProposal 0 4 28 := ⟨data28,rfl,rfl,sharedCharacters,corners,checked28⟩

def data29 : Proposal := ⟨4,29,3880866901732,3398969973487,4362763829977,0,0⟩
theorem checked29 : AcceptsUsing corners sharedCharacters (factor 0) data29 := by decide +kernel
def certificate29 : CheckedProposal 0 4 29 := ⟨data29,rfl,rfl,sharedCharacters,corners,checked29⟩

def data30 : Proposal := ⟨4,30,4429062944271,3729155479795,5128970408746,0,0⟩
theorem checked30 : AcceptsUsing corners sharedCharacters (factor 0) data30 := by decide +kernel
def certificate30 : CheckedProposal 0 4 30 := ⟨data30,rfl,rfl,sharedCharacters,corners,checked30⟩

def data31 : Proposal := ⟨4,31,5250160528639,4288956555670,6211364501608,0,0⟩
theorem checked31 : AcceptsUsing corners sharedCharacters (factor 0) data31 := by decide +kernel
def certificate31 : CheckedProposal 0 4 31 := ⟨data31,rfl,rfl,sharedCharacters,corners,checked31⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 16
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate16
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 17
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate17
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 18
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate18
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 19
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate19
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 20
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate20
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 21
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate21
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 22
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate22
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 23
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate23
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 24
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate24
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 25
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate25
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 26
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate26
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 27
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate27
                        ·
                          by_cases h : k = 0 ∧ i = 4 ∧ j = 28
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate28
                          ·
                            by_cases h : k = 0 ∧ i = 4 ∧ j = 29
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate29
                            ·
                              by_cases h : k = 0 ∧ i = 4 ∧ j = 30
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate30
                              ·
                                by_cases h : k = 0 ∧ i = 4 ∧ j = 31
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

end ABG4.R42SlopeReplayLeaves.G256R004C01
