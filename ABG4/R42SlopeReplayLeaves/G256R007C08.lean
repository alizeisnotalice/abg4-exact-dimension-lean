module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R007C08

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data128 : Proposal := ⟨7,128,353597549665870,353347154923305,353847944408436,0,0⟩
theorem checked128 : AcceptsUsing corners sharedCharacters (factor 0) data128 := by decide +kernel
def certificate128 : CheckedProposal 0 7 128 := ⟨data128,rfl,rfl,sharedCharacters,corners,checked128⟩

def data129 : Proposal := ⟨7,129,353175069483255,352854837235037,353495301731474,0,0⟩
theorem checked129 : AcceptsUsing corners sharedCharacters (factor 0) data129 := by decide +kernel
def certificate129 : CheckedProposal 0 7 129 := ⟨data129,rfl,rfl,sharedCharacters,corners,checked129⟩

def data130 : Proposal := ⟨7,130,352663327515889,352273210327354,353053444704423,0,0⟩
theorem checked130 : AcceptsUsing corners sharedCharacters (factor 0) data130 := by decide +kernel
def certificate130 : CheckedProposal 0 7 130 := ⟨data130,rfl,rfl,sharedCharacters,corners,checked130⟩

def data131 : Proposal := ⟨7,131,352062141376819,351602067031018,352522215722620,0,0⟩
theorem checked131 : AcceptsUsing corners sharedCharacters (factor 0) data131 := by decide +kernel
def certificate131 : CheckedProposal 0 7 131 := ⟨data131,rfl,rfl,sharedCharacters,corners,checked131⟩

def data132 : Proposal := ⟨7,132,351371296675117,350841168148258,351901425201976,0,0⟩
theorem checked132 : AcceptsUsing corners sharedCharacters (factor 0) data132 := by decide +kernel
def certificate132 : CheckedProposal 0 7 132 := ⟨data132,rfl,rfl,sharedCharacters,corners,checked132⟩

def data133 : Proposal := ⟨7,133,350590546888579,349990242314457,351190851462701,0,0⟩
theorem checked133 : AcceptsUsing corners sharedCharacters (factor 0) data133 := by decide +kernel
def certificate133 : CheckedProposal 0 7 133 := ⟨data133,rfl,rfl,sharedCharacters,corners,checked133⟩

def data134 : Proposal := ⟨7,134,349719613224776,349048985850398,350390240599154,0,0⟩
theorem checked134 : AcceptsUsing corners sharedCharacters (factor 0) data134 := by decide +kernel
def certificate134 : CheckedProposal 0 7 134 := ⟨data134,rfl,rfl,sharedCharacters,corners,checked134⟩

def data135 : Proposal := ⟨7,135,348758184473795,348017062608864,349499306338727,0,0⟩
theorem checked135 : AcceptsUsing corners sharedCharacters (factor 0) data135 := by decide +kernel
def certificate135 : CheckedProposal 0 7 135 := ⟨data135,rfl,rfl,sharedCharacters,corners,checked135⟩

def data136 : Proposal := ⟨7,136,347705916856663,346894103820113,348517729893213,0,0⟩
theorem checked136 : AcceptsUsing corners sharedCharacters (factor 0) data136 := by decide +kernel
def certificate136 : CheckedProposal 0 7 136 := ⟨data136,rfl,rfl,sharedCharacters,corners,checked136⟩

def data137 : Proposal := ⟨7,137,346562433874223,345679707941604,347445159806843,0,0⟩
theorem checked137 : AcceptsUsing corners sharedCharacters (factor 0) data137 := by decide +kernel
def certificate137 : CheckedProposal 0 7 137 := ⟨data137,rfl,rfl,sharedCharacters,corners,checked137⟩

def data138 : Proposal := ⟨7,138,345327326162122,344373428937843,346281223386400,0,0⟩
theorem checked138 : AcceptsUsing corners sharedCharacters (factor 0) data138 := by decide +kernel
def certificate138 : CheckedProposal 0 7 138 := ⟨data138,rfl,rfl,sharedCharacters,corners,checked138⟩

def data139 : Proposal := ⟨7,139,344000151358554,342974738242611,345025564474498,0,0⟩
theorem checked139 : AcceptsUsing corners sharedCharacters (factor 0) data139 := by decide +kernel
def certificate139 : CheckedProposal 0 7 139 := ⟨data139,rfl,rfl,sharedCharacters,corners,checked139⟩

def data140 : Proposal := ⟨7,140,342580433992640,341483201770854,343677666214426,0,0⟩
theorem checked140 : AcceptsUsing corners sharedCharacters (factor 0) data140 := by decide +kernel
def certificate140 : CheckedProposal 0 7 140 := ⟨data140,rfl,rfl,sharedCharacters,corners,checked140⟩

def data141 : Proposal := ⟨7,141,341067665402625,339898285636012,342237045169239,0,0⟩
theorem checked141 : AcceptsUsing corners sharedCharacters (factor 0) data141 := by decide +kernel
def certificate141 : CheckedProposal 0 7 141 := ⟨data141,rfl,rfl,sharedCharacters,corners,checked141⟩

def data142 : Proposal := ⟨7,142,339461303694730,338219422750237,340703184639222,0,0⟩
theorem checked142 : AcceptsUsing corners sharedCharacters (factor 0) data142 := by decide +kernel
def certificate142 : CheckedProposal 0 7 142 := ⟨data142,rfl,rfl,sharedCharacters,corners,checked142⟩

def data143 : Proposal := ⟨7,143,337760773755277,336446012879140,339075534631414,0,0⟩
theorem checked143 : AcceptsUsing corners sharedCharacters (factor 0) data143 := by decide +kernel
def certificate143 : CheckedProposal 0 7 143 := ⟨data143,rfl,rfl,sharedCharacters,corners,checked143⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 7 ∧ j = 128
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate128
  ·
    by_cases h : k = 0 ∧ i = 7 ∧ j = 129
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate129
    ·
      by_cases h : k = 0 ∧ i = 7 ∧ j = 130
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate130
      ·
        by_cases h : k = 0 ∧ i = 7 ∧ j = 131
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate131
        ·
          by_cases h : k = 0 ∧ i = 7 ∧ j = 132
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate132
          ·
            by_cases h : k = 0 ∧ i = 7 ∧ j = 133
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate133
            ·
              by_cases h : k = 0 ∧ i = 7 ∧ j = 134
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate134
              ·
                by_cases h : k = 0 ∧ i = 7 ∧ j = 135
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate135
                ·
                  by_cases h : k = 0 ∧ i = 7 ∧ j = 136
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate136
                  ·
                    by_cases h : k = 0 ∧ i = 7 ∧ j = 137
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate137
                    ·
                      by_cases h : k = 0 ∧ i = 7 ∧ j = 138
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate138
                      ·
                        by_cases h : k = 0 ∧ i = 7 ∧ j = 139
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate139
                        ·
                          by_cases h : k = 0 ∧ i = 7 ∧ j = 140
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate140
                          ·
                            by_cases h : k = 0 ∧ i = 7 ∧ j = 141
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate141
                            ·
                              by_cases h : k = 0 ∧ i = 7 ∧ j = 142
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate142
                              ·
                                by_cases h : k = 0 ∧ i = 7 ∧ j = 143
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

end ABG4.R42SlopeReplayLeaves.G256R007C08
