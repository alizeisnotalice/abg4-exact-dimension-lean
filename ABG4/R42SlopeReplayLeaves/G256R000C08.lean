module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R000C08

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data128 : Proposal := ⟨0,128,353869583231695,353797123155234,353942043308155,0,0⟩
theorem checked128 : AcceptsUsing corners sharedCharacters (factor 0) data128 := by decide +kernel
def certificate128 : CheckedProposal 0 0 128 := ⟨data128,rfl,rfl,sharedCharacters,corners,checked128⟩

def data129 : Proposal := ⟨0,129,353758141708726,353615510774984,353900772642467,0,0⟩
theorem checked129 : AcceptsUsing corners sharedCharacters (factor 0) data129 := by decide +kernel
def certificate129 : CheckedProposal 0 0 129 := ⟨data129,rfl,rfl,sharedCharacters,corners,checked129⟩

def data130 : Proposal := ⟨0,130,353557505198360,353344699995262,353770310401458,0,0⟩
theorem checked130 : AcceptsUsing corners sharedCharacters (factor 0) data130 := by decide +kernel
def certificate130 : CheckedProposal 0 0 130 := ⟨data130,rfl,rfl,sharedCharacters,corners,checked130⟩

def data131 : Proposal := ⟨0,131,353267602068888,352984594177374,353550609960401,0,0⟩
theorem checked131 : AcceptsUsing corners sharedCharacters (factor 0) data131 := by decide +kernel
def certificate131 : CheckedProposal 0 0 131 := ⟨data131,rfl,rfl,sharedCharacters,corners,checked131⟩

def data132 : Proposal := ⟨0,132,352888328791280,352535064783164,353241592799397,0,0⟩
theorem checked132 : AcceptsUsing corners sharedCharacters (factor 0) data132 := by decide +kernel
def certificate132 : CheckedProposal 0 0 132 := ⟨data132,rfl,rfl,sharedCharacters,corners,checked132⟩

def data133 : Proposal := ⟨0,133,352419549873892,351995951294952,352843148452832,0,0⟩
theorem checked133 : AcceptsUsing corners sharedCharacters (factor 0) data133 := by decide +kernel
def certificate133 : CheckedProposal 0 0 133 := ⟨data133,rfl,rfl,sharedCharacters,corners,checked133⟩

def data134 : Proposal := ⟨0,134,351861097779034,351367061118474,352355134439594,0,0⟩
theorem checked134 : AcceptsUsing corners sharedCharacters (factor 0) data134 := by decide +kernel
def certificate134 : CheckedProposal 0 0 134 := ⟨data134,rfl,rfl,sharedCharacters,corners,checked134⟩

def data135 : Proposal := ⟨0,135,351212772823058,350648169470792,351777376175324,0,0⟩
theorem checked135 : AcceptsUsing corners sharedCharacters (factor 0) data135 := by decide +kernel
def certificate135 : CheckedProposal 0 0 135 := ⟨data135,rfl,rfl,sharedCharacters,corners,checked135⟩

def data136 : Proposal := ⟨0,136,350474343062039,349839019255634,351109666868444,0,0⟩
theorem checked136 : AcceptsUsing corners sharedCharacters (factor 0) data136 := by decide +kernel
def certificate136 : CheckedProposal 0 0 136 := ⟨data136,rfl,rfl,sharedCharacters,corners,checked136⟩

def data137 : Proposal := ⟨0,137,349645544165668,348939320929200,350351767402135,0,0⟩
theorem checked137 : AcceptsUsing corners sharedCharacters (factor 0) data137 := by decide +kernel
def certificate137 : CheckedProposal 0 0 137 := ⟨data137,rfl,rfl,sharedCharacters,corners,checked137⟩

def data138 : Proposal := ⟨0,138,348726079282542,347948752360083,349503406205000,0,0⟩
theorem checked138 : AcceptsUsing corners sharedCharacters (factor 0) data138 := by decide +kernel
def certificate138 : CheckedProposal 0 0 138 := ⟨data138,rfl,rfl,sharedCharacters,corners,checked138⟩

def data139 : Proposal := ⟨0,139,347715618900689,346866958687676,348564279113702,0,0⟩
theorem checked139 : AcceptsUsing corners sharedCharacters (factor 0) data139 := by decide +kernel
def certificate139 : CheckedProposal 0 0 139 := ⟨data139,rfl,rfl,sharedCharacters,corners,checked139⟩

def data140 : Proposal := ⟨0,140,346613800707910,345693552184255,347534049231564,0,0⟩
theorem checked140 : AcceptsUsing corners sharedCharacters (factor 0) data140 := by decide +kernel
def certificate140 : CheckedProposal 0 0 140 := ⟨data140,rfl,rfl,sharedCharacters,corners,checked140⟩

def data141 : Proposal := ⟨0,141,345420229457375,344428112126884,346412346787865,0,0⟩
theorem checked141 : AcceptsUsing corners sharedCharacters (factor 0) data141 := by decide +kernel
def certificate141 : CheckedProposal 0 0 141 := ⟨data141,rfl,rfl,sharedCharacters,corners,checked141⟩

def data142 : Proposal := ⟨0,142,344134476844907,343070121889762,345198831800053,0,0⟩
theorem checked142 : AcceptsUsing corners sharedCharacters (factor 0) data142 := by decide +kernel
def certificate142 : CheckedProposal 0 0 142 := ⟨data142,rfl,rfl,sharedCharacters,corners,checked142⟩

def data143 : Proposal := ⟨0,143,342756081405517,341619132242549,343893030568485,0,0⟩
theorem checked143 : AcceptsUsing corners sharedCharacters (factor 0) data143 := by decide +kernel
def certificate143 : CheckedProposal 0 0 143 := ⟨data143,rfl,rfl,sharedCharacters,corners,checked143⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 0 ∧ j = 128
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate128
  ·
    by_cases h : k = 0 ∧ i = 0 ∧ j = 129
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate129
    ·
      by_cases h : k = 0 ∧ i = 0 ∧ j = 130
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate130
      ·
        by_cases h : k = 0 ∧ i = 0 ∧ j = 131
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate131
        ·
          by_cases h : k = 0 ∧ i = 0 ∧ j = 132
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate132
          ·
            by_cases h : k = 0 ∧ i = 0 ∧ j = 133
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate133
            ·
              by_cases h : k = 0 ∧ i = 0 ∧ j = 134
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate134
              ·
                by_cases h : k = 0 ∧ i = 0 ∧ j = 135
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate135
                ·
                  by_cases h : k = 0 ∧ i = 0 ∧ j = 136
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate136
                  ·
                    by_cases h : k = 0 ∧ i = 0 ∧ j = 137
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate137
                    ·
                      by_cases h : k = 0 ∧ i = 0 ∧ j = 138
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate138
                      ·
                        by_cases h : k = 0 ∧ i = 0 ∧ j = 139
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate139
                        ·
                          by_cases h : k = 0 ∧ i = 0 ∧ j = 140
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate140
                          ·
                            by_cases h : k = 0 ∧ i = 0 ∧ j = 141
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate141
                            ·
                              by_cases h : k = 0 ∧ i = 0 ∧ j = 142
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate142
                              ·
                                by_cases h : k = 0 ∧ i = 0 ∧ j = 143
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate143
                                ·
                                  exact none

#print axioms checked128
#print axioms checked129
#print axioms checked130
#print axioms checked131
#print axioms checked132
#print axioms checked133
#print axioms checked134
#print axioms checked135
#print axioms checked136
#print axioms checked137
#print axioms checked138
#print axioms checked139
#print axioms checked140
#print axioms checked141
#print axioms checked142
#print axioms checked143

end ABG4.R42SlopeReplayLeaves.G256R000C08
