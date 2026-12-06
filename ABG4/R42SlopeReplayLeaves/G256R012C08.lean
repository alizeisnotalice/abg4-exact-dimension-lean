module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C08

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data128 : Proposal := ⟨12,128,353284879510260,352910220112123,353659538908396,0,0⟩
theorem checked128 : AcceptsUsing corners sharedCharacters (factor 0) data128 := by decide +kernel
def certificate128 : CheckedProposal 0 12 128 := ⟨data128,rfl,rfl,sharedCharacters,corners,checked128⟩

def data129 : Proposal := ⟨12,129,352643177303099,352199224540731,353087130065467,0,0⟩
theorem checked129 : AcceptsUsing corners sharedCharacters (factor 0) data129 := by decide +kernel
def certificate129 : CheckedProposal 0 12 129 := ⟨data129,rfl,rfl,sharedCharacters,corners,checked129⟩

def data130 : Proposal := ⟨12,130,351912297666918,351398978025923,352425617307913,0,0⟩
theorem checked130 : AcceptsUsing corners sharedCharacters (factor 0) data130 := by decide +kernel
def certificate130 : CheckedProposal 0 12 130 := ⟨data130,rfl,rfl,sharedCharacters,corners,checked130⟩

def data131 : Proposal := ⟨12,131,351091981552784,350509197211590,351674765893978,0,0⟩
theorem checked131 : AcceptsUsing corners sharedCharacters (factor 0) data131 := by decide +kernel
def certificate131 : CheckedProposal 0 12 131 := ⟨data131,rfl,rfl,sharedCharacters,corners,checked131⟩

def data132 : Proposal := ⟨12,132,350181937968264,349529566771783,350834309164746,0,0⟩
theorem checked132 : AcceptsUsing corners sharedCharacters (factor 0) data132 := by decide +kernel
def certificate132 : CheckedProposal 0 12 132 := ⟨data132,rfl,rfl,sharedCharacters,corners,checked132⟩

def data133 : Proposal := ⟨12,133,349181843813236,348459739239861,349903948386611,0,0⟩
theorem checked133 : AcceptsUsing corners sharedCharacters (factor 0) data133 := by decide +kernel
def certificate133 : CheckedProposal 0 12 133 := ⟨data133,rfl,rfl,sharedCharacters,corners,checked133⟩

def data134 : Proposal := ⟨12,134,348091343710973,347299334836067,348883352585879,0,0⟩
theorem checked134 : AcceptsUsing corners sharedCharacters (factor 0) data134 := by decide +kernel
def certificate134 : CheckedProposal 0 12 134 := ⟨data134,rfl,rfl,sharedCharacters,corners,checked134⟩

def data135 : Proposal := ⟨12,135,346910049839311,346047941298907,347772158379716,0,0⟩
theorem checked135 : AcceptsUsing corners sharedCharacters (factor 0) data135 := by decide +kernel
def certificate135 : CheckedProposal 0 12 135 := ⟨data135,rfl,rfl,sharedCharacters,corners,checked135⟩

def data136 : Proposal := ⟨12,136,345637541767564,344705063557495,346570019977632,0,0⟩
theorem checked136 : AcceptsUsing corners sharedCharacters (factor 0) data136 := by decide +kernel
def certificate136 : CheckedProposal 0 12 136 := ⟨data136,rfl,rfl,sharedCharacters,corners,checked136⟩

def data137 : Proposal := ⟨12,137,344273366305893,343270235622986,345276496988801,0,0⟩
theorem checked137 : AcceptsUsing corners sharedCharacters (factor 0) data137 := by decide +kernel
def certificate137 : CheckedProposal 0 12 137 := ⟨data137,rfl,rfl,sharedCharacters,corners,checked137⟩

def data138 : Proposal := ⟨12,138,342817037375026,341742979174231,343891095575822,0,0⟩
theorem checked138 : AcceptsUsing corners sharedCharacters (factor 0) data138 := by decide +kernel
def certificate138 : CheckedProposal 0 12 138 := ⟨data138,rfl,rfl,sharedCharacters,corners,checked138⟩

def data139 : Proposal := ⟨12,139,341268035905600,340122750572901,342413321238299,0,0⟩
theorem checked139 : AcceptsUsing corners sharedCharacters (factor 0) data139 := by decide +kernel
def certificate139 : CheckedProposal 0 12 139 := ⟨data139,rfl,rfl,sharedCharacters,corners,checked139⟩

def data140 : Proposal := ⟨12,140,339625809778020,338408973171801,340842646384240,0,0⟩
theorem checked140 : AcceptsUsing corners sharedCharacters (factor 0) data140 := by decide +kernel
def certificate140 : CheckedProposal 0 12 140 := ⟨data140,rfl,rfl,sharedCharacters,corners,checked140⟩

def data141 : Proposal := ⟨12,141,337889773815605,336601037349230,339178510281981,0,0⟩
theorem checked141 : AcceptsUsing corners sharedCharacters (factor 0) data141 := by decide +kernel
def certificate141 : CheckedProposal 0 12 141 := ⟨data141,rfl,rfl,sharedCharacters,corners,checked141⟩

def data142 : Proposal := ⟨12,142,336059309845958,334698300623093,337420319068822,0,0⟩
theorem checked142 : AcceptsUsing corners sharedCharacters (factor 0) data142 := by decide +kernel
def certificate142 : CheckedProposal 0 12 142 := ⟨data142,rfl,rfl,sharedCharacters,corners,checked142⟩

def data143 : Proposal := ⟨12,143,334133766848064,332700087864193,335567445831935,0,0⟩
theorem checked143 : AcceptsUsing corners sharedCharacters (factor 0) data143 := by decide +kernel
def certificate143 : CheckedProposal 0 12 143 := ⟨data143,rfl,rfl,sharedCharacters,corners,checked143⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 128
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate128
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 129
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate129
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 130
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate130
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 131
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate131
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 132
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate132
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 133
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate133
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 134
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate134
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 135
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate135
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 136
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate136
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 137
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate137
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 138
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate138
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 139
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate139
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 140
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate140
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 141
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate141
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 142
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate142
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 143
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

end ABG4.R42SlopeReplayLeaves.G256R012C08
