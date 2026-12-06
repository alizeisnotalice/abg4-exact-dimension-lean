module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C01

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data16 : Proposal := ⟨12,16,3982271457894,3725418581571,4239124334217,0,0⟩
theorem checked16 : AcceptsUsing corners sharedCharacters (factor 0) data16 := by decide +kernel
def certificate16 : CheckedProposal 0 12 16 := ⟨data16,rfl,rfl,sharedCharacters,corners,checked16⟩

def data17 : Proposal := ⟨12,17,3786088788807,3534665950007,4037511627607,0,0⟩
theorem checked17 : AcceptsUsing corners sharedCharacters (factor 0) data17 := by decide +kernel
def certificate17 : CheckedProposal 0 12 17 := ⟨data17,rfl,rfl,sharedCharacters,corners,checked17⟩

def data18 : Proposal := ⟨12,18,3607506754831,3374113820431,3840899689230,0,0⟩
theorem checked18 : AcceptsUsing corners sharedCharacters (factor 0) data18 := by decide +kernel
def certificate18 : CheckedProposal 0 12 18 := ⟨data18,rfl,rfl,sharedCharacters,corners,checked18⟩

def data19 : Proposal := ⟨12,19,3462389550721,3262610880117,3662168221326,0,0⟩
theorem checked19 : AcceptsUsing corners sharedCharacters (factor 0) data19 := by decide +kernel
def certificate19 : CheckedProposal 0 12 19 := ⟨data19,rfl,rfl,sharedCharacters,corners,checked19⟩

def data20 : Proposal := ⟨12,20,3370270072414,3223123207150,3517416937678,0,0⟩
theorem checked20 : AcceptsUsing corners sharedCharacters (factor 0) data20 := by decide +kernel
def certificate20 : CheckedProposal 0 12 20 := ⟨data20,rfl,rfl,sharedCharacters,corners,checked20⟩

def data21 : Proposal := ⟨12,21,3354857174967,3225244586445,3484469763489,0,0⟩
theorem checked21 : AcceptsUsing corners sharedCharacters (factor 0) data21 := by decide +kernel
def certificate21 : CheckedProposal 0 12 21 := ⟨data21,rfl,rfl,sharedCharacters,corners,checked21⟩

def data22 : Proposal := ⟨12,22,3444500963072,3188712291479,3700289634665,0,0⟩
theorem checked22 : AcceptsUsing corners sharedCharacters (factor 0) data22 := by decide +kernel
def certificate22 : CheckedProposal 0 12 22 := ⟨data22,rfl,rfl,sharedCharacters,corners,checked22⟩

def data23 : Proposal := ⟨12,23,3672517053714,3257607389383,4087426718045,0,0⟩
theorem checked23 : AcceptsUsing corners sharedCharacters (factor 0) data23 := by decide +kernel
def certificate23 : CheckedProposal 0 12 23 := ⟨data23,rfl,rfl,sharedCharacters,corners,checked23⟩

def data24 : Proposal := ⟨12,24,4077214765155,3466490869375,4687938660934,0,0⟩
theorem checked24 : AcceptsUsing corners sharedCharacters (factor 0) data24 := by decide +kernel
def certificate24 : CheckedProposal 0 12 24 := ⟨data24,rfl,rfl,sharedCharacters,corners,checked24⟩

def data25 : Proposal := ⟨12,25,4701411884045,3855394019928,5547429748161,0,0⟩
theorem checked25 : AcceptsUsing corners sharedCharacters (factor 0) data25 := by decide +kernel
def certificate25 : CheckedProposal 0 12 25 := ⟨data25,rfl,rfl,sharedCharacters,corners,checked25⟩

def data26 : Proposal := ⟨12,26,5591173072639,4469386405926,6712959739351,0,0⟩
theorem checked26 : AcceptsUsing corners sharedCharacters (factor 0) data26 := by decide +kernel
def certificate26 : CheckedProposal 0 12 26 := ⟨data26,rfl,rfl,sharedCharacters,corners,checked26⟩

def data27 : Proposal := ⟨12,27,6793525366744,5357259499685,8229791233803,0,0⟩
theorem checked27 : AcceptsUsing corners sharedCharacters (factor 0) data27 := by decide +kernel
def certificate27 : CheckedProposal 0 12 27 := ⟨data27,rfl,rfl,sharedCharacters,corners,checked27⟩

def data28 : Proposal := ⟨12,28,8353045457675,6568997653613,10137093261737,0,0⟩
theorem checked28 : AcceptsUsing corners sharedCharacters (factor 0) data28 := by decide +kernel
def certificate28 : CheckedProposal 0 12 28 := ⟨data28,rfl,rfl,sharedCharacters,corners,checked28⟩

def data29 : Proposal := ⟨12,29,10307526965551,8151877361654,12463176569448,0,0⟩
theorem checked29 : AcceptsUsing corners sharedCharacters (factor 0) data29 := by decide +kernel
def certificate29 : CheckedProposal 0 12 29 := ⟨data29,rfl,rfl,sharedCharacters,corners,checked29⟩

def data30 : Proposal := ⟨12,30,12683385914653,10145451234141,15221320595166,0,0⟩
theorem checked30 : AcceptsUsing corners sharedCharacters (factor 0) data30 := by decide +kernel
def certificate30 : CheckedProposal 0 12 30 := ⟨data30,rfl,rfl,sharedCharacters,corners,checked30⟩

def data31 : Proposal := ⟨12,31,15491868032035,12576280280053,18407455784018,0,0⟩
theorem checked31 : AcceptsUsing corners sharedCharacters (factor 0) data31 := by decide +kernel
def certificate31 : CheckedProposal 0 12 31 := ⟨data31,rfl,rfl,sharedCharacters,corners,checked31⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 16
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate16
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 17
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate17
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 18
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate18
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 19
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate19
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 20
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate20
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 21
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate21
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 22
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate22
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 23
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate23
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 24
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate24
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 25
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate25
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 26
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate26
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 27
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate27
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 28
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate28
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 29
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate29
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 30
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate30
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 31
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

end ABG4.R42SlopeReplayLeaves.G256R012C01
