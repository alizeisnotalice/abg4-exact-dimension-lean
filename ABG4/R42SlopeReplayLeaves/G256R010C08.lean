module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C08

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data128 : Proposal := ⟨10,128,353421106629844,353095747201583,353746466058105,0,0⟩
theorem checked128 : AcceptsUsing corners sharedCharacters (factor 0) data128 := by decide +kernel
def certificate128 : CheckedProposal 0 10 128 := ⟨data128,rfl,rfl,sharedCharacters,corners,checked128⟩

def data129 : Proposal := ⟨10,129,352866644180933,352471738799923,353261549561944,0,0⟩
theorem checked129 : AcceptsUsing corners sharedCharacters (factor 0) data129 := by decide +kernel
def certificate129 : CheckedProposal 0 10 129 := ⟨data129,rfl,rfl,sharedCharacters,corners,checked129⟩

def data130 : Proposal := ⟨10,130,352222954403645,351758439153550,352687469653740,0,0⟩
theorem checked130 : AcceptsUsing corners sharedCharacters (factor 0) data130 := by decide +kernel
def certificate130 : CheckedProposal 0 10 130 := ⟨data130,rfl,rfl,sharedCharacters,corners,checked130⟩

def data131 : Proposal := ⟨10,131,351489808498809,350955594920244,352024022077374,0,0⟩
theorem checked131 : AcceptsUsing corners sharedCharacters (factor 0) data131 := by decide +kernel
def certificate131 : CheckedProposal 0 10 131 := ⟨data131,rfl,rfl,sharedCharacters,corners,checked131⟩

def data132 : Proposal := ⟨10,132,350666945677970,350062920740538,351270970615403,0,0⟩
theorem checked132 : AcceptsUsing corners sharedCharacters (factor 0) data132 := by decide +kernel
def certificate132 : CheckedProposal 0 10 132 := ⟨data132,rfl,rfl,sharedCharacters,corners,checked132⟩

def data133 : Proposal := ⟨10,133,349754073012802,349080099078481,350428046947122,0,0⟩
theorem checked133 : AcceptsUsing corners sharedCharacters (factor 0) data133 := by decide +kernel
def certificate133 : CheckedProposal 0 10 133 := ⟨data133,rfl,rfl,sharedCharacters,corners,checked133⟩

def data134 : Proposal := ⟨10,134,348750865276758,348006780057401,349494950496114,0,0⟩
theorem checked134 : AcceptsUsing corners sharedCharacters (factor 0) data134 := by decide +kernel
def certificate134 : CheckedProposal 0 10 134 := ⟨data134,rfl,rfl,sharedCharacters,corners,checked134⟩

def data135 : Proposal := ⟨10,135,347656964783155,346842581295366,348471348270945,0,0⟩
theorem checked135 : AcceptsUsing corners sharedCharacters (factor 0) data135 := by decide +kernel
def certificate135 : CheckedProposal 0 10 135 := ⟨data135,rfl,rfl,sharedCharacters,corners,checked135⟩

def data136 : Proposal := ⟨10,136,346471981224640,345587087745913,347356874703366,0,0⟩
theorem checked136 : AcceptsUsing corners sharedCharacters (factor 0) data136 := by decide +kernel
def certificate136 : CheckedProposal 0 10 136 := ⟨data136,rfl,rfl,sharedCharacters,corners,checked136⟩

def data137 : Proposal := ⟨10,137,345195491519928,344239800196271,346151182843584,0,0⟩
theorem checked137 : AcceptsUsing corners sharedCharacters (factor 0) data137 := by decide +kernel
def certificate137 : CheckedProposal 0 10 137 := ⟨data137,rfl,rfl,sharedCharacters,corners,checked137⟩

def data138 : Proposal := ⟨10,138,343827039674759,342800252626603,344853826722914,0,0⟩
theorem checked138 : AcceptsUsing corners sharedCharacters (factor 0) data138 := by decide +kernel
def certificate138 : CheckedProposal 0 10 138 := ⟨data138,rfl,rfl,sharedCharacters,corners,checked138⟩

def data139 : Proposal := ⟨10,139,342366136665233,341267961586589,343464311743877,0,0⟩
theorem checked139 : AcceptsUsing corners sharedCharacters (factor 0) data139 := by decide +kernel
def certificate139 : CheckedProposal 0 10 139 := ⟨data139,rfl,rfl,sharedCharacters,corners,checked139⟩

def data140 : Proposal := ⟨10,140,340812260353115,339642380055070,341982140651160,0,0⟩
theorem checked140 : AcceptsUsing corners sharedCharacters (factor 0) data140 := by decide +kernel
def certificate140 : CheckedProposal 0 10 140 := ⟨data140,rfl,rfl,sharedCharacters,corners,checked140⟩

def data141 : Proposal := ⟨10,141,339164855444357,337922927898115,340406782990600,0,0⟩
theorem checked141 : AcceptsUsing corners sharedCharacters (factor 0) data141 := by decide +kernel
def certificate141 : CheckedProposal 0 10 141 := ⟨data141,rfl,rfl,sharedCharacters,corners,checked141⟩

def data142 : Proposal := ⟨10,142,337423333504020,336108991927939,338737675080100,0,0⟩
theorem checked142 : AcceptsUsing corners sharedCharacters (factor 0) data142 := by decide +kernel
def certificate142 : CheckedProposal 0 10 142 := ⟨data142,rfl,rfl,sharedCharacters,corners,checked142⟩

def data143 : Proposal := ⟨10,143,335587073042994,334199926045610,336974220040379,0,0⟩
theorem checked143 : AcceptsUsing corners sharedCharacters (factor 0) data143 := by decide +kernel
def certificate143 : CheckedProposal 0 10 143 := ⟨data143,rfl,rfl,sharedCharacters,corners,checked143⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 128
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate128
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 129
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate129
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 130
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate130
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 131
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate131
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 132
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate132
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 133
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate133
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 134
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate134
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 135
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate135
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 136
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate136
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 137
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate137
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 138
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate138
                      ·
                        by_cases h : k = 0 ∧ i = 10 ∧ j = 139
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate139
                        ·
                          by_cases h : k = 0 ∧ i = 10 ∧ j = 140
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate140
                          ·
                            by_cases h : k = 0 ∧ i = 10 ∧ j = 141
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate141
                            ·
                              by_cases h : k = 0 ∧ i = 10 ∧ j = 142
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate142
                              ·
                                by_cases h : k = 0 ∧ i = 10 ∧ j = 143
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

end ABG4.R42SlopeReplayLeaves.G256R010C08
