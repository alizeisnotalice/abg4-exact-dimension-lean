module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R011C01

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data16 : Proposal := ⟨11,16,4164511002822,3912253013280,4416768992365,0,0⟩
theorem checked16 : AcceptsUsing corners sharedCharacters (factor 0) data16 := by decide +kernel
def certificate16 : CheckedProposal 0 11 16 := ⟨data16,rfl,rfl,sharedCharacters,corners,checked16⟩

def data17 : Proposal := ⟨11,17,3959895765987,3704093100131,4215698431842,0,0⟩
theorem checked17 : AcceptsUsing corners sharedCharacters (factor 0) data17 := by decide +kernel
def certificate17 : CheckedProposal 0 11 17 := ⟨data17,rfl,rfl,sharedCharacters,corners,checked17⟩

def data18 : Proposal := ⟨11,18,3762121811822,3513414450948,4010829172697,0,0⟩
theorem checked18 : AcceptsUsing corners sharedCharacters (factor 0) data18 := by decide +kernel
def certificate18 : CheckedProposal 0 11 18 := ⟨data18,rfl,rfl,sharedCharacters,corners,checked18⟩

def data19 : Proposal := ⟨11,19,3584861826619,3356580411957,3813143241280,0,0⟩
theorem checked19 : AcceptsUsing corners sharedCharacters (factor 0) data19 := by decide +kernel
def certificate19 : CheckedProposal 0 11 19 := ⟨data19,rfl,rfl,sharedCharacters,corners,checked19⟩

def data20 : Proposal := ⟨11,20,3445153548285,3253757293404,3636549803166,0,0⟩
theorem checked20 : AcceptsUsing corners sharedCharacters (factor 0) data20 := by decide +kernel
def certificate20 : CheckedProposal 0 11 20 := ⟨data20,rfl,rfl,sharedCharacters,corners,checked20⟩

def data21 : Proposal := ⟨11,21,3363916497774,3229458740474,3498374255075,0,0⟩
theorem checked21 : AcceptsUsing corners sharedCharacters (factor 0) data21 := by decide +kernel
def certificate21 : CheckedProposal 0 11 21 := ⟨data21,rfl,rfl,sharedCharacters,corners,checked21⟩

def data22 : Proposal := ⟨11,22,3366475484274,3215097147278,3517853821271,0,0⟩
theorem checked22 : AcceptsUsing corners sharedCharacters (factor 0) data22 := by decide +kernel
def certificate22 : CheckedProposal 0 11 22 := ⟨data22,rfl,rfl,sharedCharacters,corners,checked22⟩

def data23 : Proposal := ⟨11,23,3483022798806,3198160833034,3767884764578,0,0⟩
theorem checked23 : AcceptsUsing corners sharedCharacters (factor 0) data23 := by decide +kernel
def certificate23 : CheckedProposal 0 11 23 := ⟨data23,rfl,rfl,sharedCharacters,corners,checked23⟩

def data24 : Proposal := ⟨11,24,3748902969051,3296227210015,4201578728087,0,0⟩
theorem checked24 : AcceptsUsing corners sharedCharacters (factor 0) data24 := by decide +kernel
def certificate24 : CheckedProposal 0 11 24 := ⟨data24,rfl,rfl,sharedCharacters,corners,checked24⟩

def data25 : Proposal := ⟨11,25,4204541747697,3546042950548,4863040544847,0,0⟩
theorem checked25 : AcceptsUsing corners sharedCharacters (factor 0) data25 := by decide +kernel
def certificate25 : CheckedProposal 0 11 25 := ⟨data25,rfl,rfl,sharedCharacters,corners,checked25⟩

def data26 : Proposal := ⟨11,26,4894775728029,3989931699123,5799619756935,0,0⟩
theorem checked26 : AcceptsUsing corners sharedCharacters (factor 0) data26 := by decide +kernel
def certificate26 : CheckedProposal 0 11 26 := ⟨data26,rfl,rfl,sharedCharacters,corners,checked26⟩

def data27 : Proposal := ⟨11,27,5867300502371,4675150706142,7059450298600,0,0⟩
theorem checked27 : AcceptsUsing corners sharedCharacters (factor 0) data27 := by decide +kernel
def certificate27 : CheckedProposal 0 11 27 := ⟨data27,rfl,rfl,sharedCharacters,corners,checked27⟩

def data28 : Proposal := ⟨11,28,7169998269392,5652231479852,8687765058931,0,0⟩
theorem checked28 : AcceptsUsing corners sharedCharacters (factor 0) data28 := by decide +kernel
def certificate28 : CheckedProposal 0 11 28 := ⟨data28,rfl,rfl,sharedCharacters,corners,checked28⟩

def data29 : Proposal := ⟨11,29,8847099029594,6971982924878,10722215134310,0,0⟩
theorem checked29 : AcceptsUsing corners sharedCharacters (factor 0) data29 := by decide +kernel
def certificate29 : CheckedProposal 0 11 29 := ⟨data29,rfl,rfl,sharedCharacters,corners,checked29⟩

def data30 : Proposal := ⟨11,30,10934509760580,8681077715665,13187941805495,0,0⟩
theorem checked30 : AcceptsUsing corners sharedCharacters (factor 0) data30 := by decide +kernel
def certificate30 : CheckedProposal 0 11 30 := ⟨data30,rfl,rfl,sharedCharacters,corners,checked30⟩

def data31 : Proposal := ⟨11,31,13455138299458,10816652387404,16093624211512,0,0⟩
theorem checked31 : AcceptsUsing corners sharedCharacters (factor 0) data31 := by decide +kernel
def certificate31 : CheckedProposal 0 11 31 := ⟨data31,rfl,rfl,sharedCharacters,corners,checked31⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 11 ∧ j = 16
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate16
  ·
    by_cases h : k = 0 ∧ i = 11 ∧ j = 17
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate17
    ·
      by_cases h : k = 0 ∧ i = 11 ∧ j = 18
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate18
      ·
        by_cases h : k = 0 ∧ i = 11 ∧ j = 19
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate19
        ·
          by_cases h : k = 0 ∧ i = 11 ∧ j = 20
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate20
          ·
            by_cases h : k = 0 ∧ i = 11 ∧ j = 21
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate21
            ·
              by_cases h : k = 0 ∧ i = 11 ∧ j = 22
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate22
              ·
                by_cases h : k = 0 ∧ i = 11 ∧ j = 23
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate23
                ·
                  by_cases h : k = 0 ∧ i = 11 ∧ j = 24
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate24
                  ·
                    by_cases h : k = 0 ∧ i = 11 ∧ j = 25
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate25
                    ·
                      by_cases h : k = 0 ∧ i = 11 ∧ j = 26
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate26
                      ·
                        by_cases h : k = 0 ∧ i = 11 ∧ j = 27
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate27
                        ·
                          by_cases h : k = 0 ∧ i = 11 ∧ j = 28
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate28
                          ·
                            by_cases h : k = 0 ∧ i = 11 ∧ j = 29
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate29
                            ·
                              by_cases h : k = 0 ∧ i = 11 ∧ j = 30
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate30
                              ·
                                by_cases h : k = 0 ∧ i = 11 ∧ j = 31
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

end ABG4.R42SlopeReplayLeaves.G256R011C01
