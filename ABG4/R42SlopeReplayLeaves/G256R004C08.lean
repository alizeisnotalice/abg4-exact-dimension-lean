module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C08

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data128 : Proposal := ⟨4,128,353738699118443,353564185726806,353913212510080,0,0⟩
theorem checked128 : AcceptsUsing corners sharedCharacters (factor 0) data128 := by decide +kernel
def certificate128 : CheckedProposal 0 4 128 := ⟨data128,rfl,rfl,sharedCharacters,corners,checked128⟩

def data129 : Proposal := ⟨4,129,353449166351627,353204617073866,353693715629389,0,0⟩
theorem checked129 : AcceptsUsing corners sharedCharacters (factor 0) data129 := by decide +kernel
def certificate129 : CheckedProposal 0 4 129 := ⟨data129,rfl,rfl,sharedCharacters,corners,checked129⟩

def data130 : Proposal := ⟨4,130,353070377784256,352755763417600,353384992150911,0,0⟩
theorem checked130 : AcceptsUsing corners sharedCharacters (factor 0) data130 := by decide +kernel
def certificate130 : CheckedProposal 0 4 130 := ⟨data130,rfl,rfl,sharedCharacters,corners,checked130⟩

def data131 : Proposal := ⟨4,131,352602198234204,352217464652928,352986931815481,0,0⟩
theorem checked131 : AcceptsUsing corners sharedCharacters (factor 0) data131 := by decide +kernel
def certificate131 : CheckedProposal 0 4 131 := ⟨data131,rfl,rfl,sharedCharacters,corners,checked131⟩

def data132 : Proposal := ⟨4,132,352044460543314,351589528682143,352499392404485,0,0⟩
theorem checked132 : AcceptsUsing corners sharedCharacters (factor 0) data132 := by decide +kernel
def certificate132 : CheckedProposal 0 4 132 := ⟨data132,rfl,rfl,sharedCharacters,corners,checked132⟩

def data133 : Proposal := ⟨4,133,351396965475598,350871731300266,351922199650930,0,0⟩
theorem checked133 : AcceptsUsing corners sharedCharacters (factor 0) data133 := by decide +kernel
def certificate133 : CheckedProposal 0 4 133 := ⟨data133,rfl,rfl,sharedCharacters,corners,checked133⟩

def data134 : Proposal := ⟨4,134,350659481600616,350063816067277,351255147133955,0,0⟩
theorem checked134 : AcceptsUsing corners sharedCharacters (factor 0) data134 := by decide +kernel
def certificate134 : CheckedProposal 0 4 134 := ⟨data134,rfl,rfl,sharedCharacters,corners,checked134⟩

def data135 : Proposal := ⟨4,135,349831745164563,349165494170184,350497996158942,0,0⟩
theorem checked135 : AcceptsUsing corners sharedCharacters (factor 0) data135 := by decide +kernel
def certificate135 : CheckedProposal 0 4 135 := ⟨data135,rfl,rfl,sharedCharacters,corners,checked135⟩

def data136 : Proposal := ⟨4,136,348913459952213,348176444278510,349650475625916,0,0⟩
theorem checked136 : AcceptsUsing corners sharedCharacters (factor 0) data136 := by decide +kernel
def certificate136 : CheckedProposal 0 4 136 := ⟨data136,rfl,rfl,sharedCharacters,corners,checked136⟩

def data137 : Proposal := ⟨4,137,347904297143481,347096312397495,348712281889468,0,0⟩
theorem checked137 : AcceptsUsing corners sharedCharacters (factor 0) data137 := by decide +kernel
def certificate137 : CheckedProposal 0 4 137 := ⟨data137,rfl,rfl,sharedCharacters,corners,checked137⟩

def data138 : Proposal := ⟨4,138,346803895169116,345924711724072,347683078614161,0,0⟩
theorem checked138 : AcceptsUsing corners sharedCharacters (factor 0) data138 := by decide +kernel
def certificate138 : CheckedProposal 0 4 138 := ⟨data138,rfl,rfl,sharedCharacters,corners,checked138⟩

def data139 : Proposal := ⟨4,139,345611859570869,344661222511681,346562496630058,0,0⟩
theorem checked139 : AcceptsUsing corners sharedCharacters (factor 0) data139 := by decide +kernel
def certificate139 : CheckedProposal 0 4 139 := ⟨data139,rfl,rfl,sharedCharacters,corners,checked139⟩

def data140 : Proposal := ⟨4,140,344327762872458,343305336186199,345350189558717,0,0⟩
theorem checked140 : AcceptsUsing corners sharedCharacters (factor 0) data140 := by decide +kernel
def certificate140 : CheckedProposal 0 4 140 := ⟨data140,rfl,rfl,sharedCharacters,corners,checked140⟩

def data141 : Proposal := ⟨4,141,342951144468781,341856591136049,344045697801513,0,0⟩
theorem checked141 : AcceptsUsing corners sharedCharacters (factor 0) data141 := by decide +kernel
def certificate141 : CheckedProposal 0 4 141 := ⟨data141,rfl,rfl,sharedCharacters,corners,checked141⟩

def data142 : Proposal := ⟨4,142,341481510542116,340314493416866,342648527667366,0,0⟩
theorem checked142 : AcceptsUsing corners sharedCharacters (factor 0) data142 := by decide +kernel
def certificate142 : CheckedProposal 0 4 142 := ⟨data142,rfl,rfl,sharedCharacters,corners,checked142⟩

def data143 : Proposal := ⟨4,143,339918334015560,338678490523450,341158177507671,0,0⟩
theorem checked143 : AcceptsUsing corners sharedCharacters (factor 0) data143 := by decide +kernel
def certificate143 : CheckedProposal 0 4 143 := ⟨data143,rfl,rfl,sharedCharacters,corners,checked143⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 128
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate128
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 129
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate129
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 130
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate130
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 131
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate131
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 132
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate132
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 133
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate133
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 134
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate134
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 135
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate135
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 136
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate136
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 137
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate137
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 138
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate138
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 139
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate139
                        ·
                          by_cases h : k = 0 ∧ i = 4 ∧ j = 140
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate140
                          ·
                            by_cases h : k = 0 ∧ i = 4 ∧ j = 141
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate141
                            ·
                              by_cases h : k = 0 ∧ i = 4 ∧ j = 142
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate142
                              ·
                                by_cases h : k = 0 ∧ i = 4 ∧ j = 143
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

end ABG4.R42SlopeReplayLeaves.G256R004C08
