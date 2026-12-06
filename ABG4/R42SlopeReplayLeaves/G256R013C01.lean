module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R013C01

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data16 : Proposal := ⟨13,16,3802348816036,3549217786810,4055479845262,0,0⟩
theorem checked16 : AcceptsUsing corners sharedCharacters (factor 0) data16 := by decide +kernel
def certificate16 : CheckedProposal 0 13 16 := ⟨data16,rfl,rfl,sharedCharacters,corners,checked16⟩

def data17 : Proposal := ⟨13,17,3624264192394,3387384029445,3861144355344,0,0⟩
theorem checked17 : AcceptsUsing corners sharedCharacters (factor 0) data17 := by decide +kernel
def certificate17 : CheckedProposal 0 13 17 := ⟨data17,rfl,rfl,sharedCharacters,corners,checked17⟩

def data18 : Proposal := ⟨13,18,3476372460966,3270553377241,3682191544690,0,0⟩
theorem checked18 : AcceptsUsing corners sharedCharacters (factor 0) data18 := by decide +kernel
def certificate18 : CheckedProposal 0 13 18 := ⟨data18,rfl,rfl,sharedCharacters,corners,checked18⟩

def data19 : Proposal := ⟨13,19,3376965152941,3220301879046,3533628426837,0,0⟩
theorem checked19 : AcceptsUsing corners sharedCharacters (factor 0) data19 := by decide +kernel
def certificate19 : CheckedProposal 0 13 19 := ⟨data19,rfl,rfl,sharedCharacters,corners,checked19⟩

def data20 : Proposal := ⟨13,20,3348293640023,3235616153021,3460971127025,0,0⟩
theorem checked20 : AcceptsUsing corners sharedCharacters (factor 0) data20 := by decide +kernel
def certificate20 : CheckedProposal 0 13 20 := ⟨data20,rfl,rfl,sharedCharacters,corners,checked20⟩

def data21 : Proposal := ⟨13,21,3417029151232,3184406534871,3649651767592,0,0⟩
theorem checked21 : AcceptsUsing corners sharedCharacters (factor 0) data21 := by decide +kernel
def certificate21 : CheckedProposal 0 13 21 := ⟨data21,rfl,rfl,sharedCharacters,corners,checked21⟩

def data22 : Proposal := ⟨13,22,3614609714065,3230403837548,3998815590582,0,0⟩
theorem checked22 : AcceptsUsing corners sharedCharacters (factor 0) data22 := by decide +kernel
def certificate22 : CheckedProposal 0 13 22 := ⟨data22,rfl,rfl,sharedCharacters,corners,checked22⟩

def data23 : Proposal := ⟨13,23,3977338810555,3406150170305,4548527450806,0,0⟩
theorem checked23 : AcceptsUsing corners sharedCharacters (factor 0) data23 := by decide +kernel
def certificate23 : CheckedProposal 0 13 23 := ⟨data23,rfl,rfl,sharedCharacters,corners,checked23⟩

def data24 : Proposal := ⟨13,24,4546042383021,3749507330346,5342577435695,0,0⟩
theorem checked24 : AcceptsUsing corners sharedCharacters (factor 0) data24 := by decide +kernel
def certificate24 : CheckedProposal 0 13 24 := ⟨data24,rfl,rfl,sharedCharacters,corners,checked24⟩

def data25 : Proposal := ⟨13,25,5365042419582,4303384987601,6426699851562,0,0⟩
theorem checked25 : AcceptsUsing corners sharedCharacters (factor 0) data25 := by decide +kernel
def certificate25 : CheckedProposal 0 13 25 := ⟨data25,rfl,rfl,sharedCharacters,corners,checked25⟩

def data26 : Proposal := ⟨13,26,6480203910824,5114699806545,7845708015104,0,0⟩
theorem checked26 : AcceptsUsing corners sharedCharacters (factor 0) data26 := by decide +kernel
def certificate26 : CheckedProposal 0 13 26 := ⟨data26,rfl,rfl,sharedCharacters,corners,checked26⟩

def data27 : Proposal := ⟨13,27,7935913240261,6232244668745,9639581811777,0,0⟩
theorem checked27 : AcceptsUsing corners sharedCharacters (factor 0) data27 := by decide +kernel
def certificate27 : CheckedProposal 0 13 27 := ⟨data27,rfl,rfl,sharedCharacters,corners,checked27⟩

def data28 : Proposal := ⟨13,28,9771101144832,7703261065548,11838941224116,0,0⟩
theorem checked28 : AcceptsUsing corners sharedCharacters (factor 0) data28 := by decide +kernel
def certificate28 : CheckedProposal 0 13 28 := ⟨data28,rfl,rfl,sharedCharacters,corners,checked28⟩

def data29 : Proposal := ⟨13,29,12014823243968,9568840068122,14460806419813,0,0⟩
theorem checked29 : AcceptsUsing corners sharedCharacters (factor 0) data29 := by decide +kernel
def certificate29 : CheckedProposal 0 13 29 := ⟨data29,rfl,rfl,sharedCharacters,corners,checked29⟩

def data30 : Proposal := ⟨13,30,14682322845537,11858818100396,17505827590678,0,0⟩
theorem checked30 : AcceptsUsing corners sharedCharacters (factor 0) data30 := by decide +kernel
def certificate30 : CheckedProposal 0 13 30 := ⟨data30,rfl,rfl,sharedCharacters,corners,checked30⟩

def data31 : Proposal := ⟨13,31,17772673131172,14587373251570,20957973010773,0,0⟩
theorem checked31 : AcceptsUsing corners sharedCharacters (factor 0) data31 := by decide +kernel
def certificate31 : CheckedProposal 0 13 31 := ⟨data31,rfl,rfl,sharedCharacters,corners,checked31⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 13 ∧ j = 16
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate16
  ·
    by_cases h : k = 0 ∧ i = 13 ∧ j = 17
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate17
    ·
      by_cases h : k = 0 ∧ i = 13 ∧ j = 18
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate18
      ·
        by_cases h : k = 0 ∧ i = 13 ∧ j = 19
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate19
        ·
          by_cases h : k = 0 ∧ i = 13 ∧ j = 20
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate20
          ·
            by_cases h : k = 0 ∧ i = 13 ∧ j = 21
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate21
            ·
              by_cases h : k = 0 ∧ i = 13 ∧ j = 22
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate22
              ·
                by_cases h : k = 0 ∧ i = 13 ∧ j = 23
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate23
                ·
                  by_cases h : k = 0 ∧ i = 13 ∧ j = 24
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate24
                  ·
                    by_cases h : k = 0 ∧ i = 13 ∧ j = 25
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate25
                    ·
                      by_cases h : k = 0 ∧ i = 13 ∧ j = 26
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate26
                      ·
                        by_cases h : k = 0 ∧ i = 13 ∧ j = 27
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate27
                        ·
                          by_cases h : k = 0 ∧ i = 13 ∧ j = 28
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate28
                          ·
                            by_cases h : k = 0 ∧ i = 13 ∧ j = 29
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate29
                            ·
                              by_cases h : k = 0 ∧ i = 13 ∧ j = 30
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate30
                              ·
                                by_cases h : k = 0 ∧ i = 13 ∧ j = 31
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

end ABG4.R42SlopeReplayLeaves.G256R013C01
