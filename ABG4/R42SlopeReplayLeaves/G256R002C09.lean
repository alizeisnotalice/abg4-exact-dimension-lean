module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data144 : Proposal := ⟨2,144,339779056357196,338517182184460,341040930529933,0,0⟩
theorem checked144 : AcceptsUsing corners sharedCharacters (factor 0) data144 := by decide +kernel
def certificate144 : CheckedProposal 0 2 144 := ⟨data144,rfl,rfl,sharedCharacters,corners,checked144⟩

def data145 : Proposal := ⟨2,145,338120272961791,336784890181176,339455655742406,0,0⟩
theorem checked145 : AcceptsUsing corners sharedCharacters (factor 0) data145 := by decide +kernel
def certificate145 : CheckedProposal 0 2 145 := ⟨data145,rfl,rfl,sharedCharacters,corners,checked145⟩

def data146 : Proposal := ⟨2,146,336366705664992,334957387441992,337776023887992,0,0⟩
theorem checked146 : AcceptsUsing corners sharedCharacters (factor 0) data146 := by decide +kernel
def certificate146 : CheckedProposal 0 2 146 := ⟨data146,rfl,rfl,sharedCharacters,corners,checked146⟩

def data147 : Proposal := ⟨2,147,334517727282576,333034021621721,336001432943431,0,0⟩
theorem checked147 : AcceptsUsing corners sharedCharacters (factor 0) data147 := by decide +kernel
def certificate147 : CheckedProposal 0 2 147 := ⟨data147,rfl,rfl,sharedCharacters,corners,checked147⟩

def data148 : Proposal := ⟨2,148,332572677858272,331014107873588,334131247842956,0,0⟩
theorem checked148 : AcceptsUsing corners sharedCharacters (factor 0) data148 := by decide +kernel
def certificate148 : CheckedProposal 0 2 148 := ⟨data148,rfl,rfl,sharedCharacters,corners,checked148⟩

def data149 : Proposal := ⟨2,149,330530865042698,328896929329916,332164800755480,0,0⟩
theorem checked149 : AcceptsUsing corners sharedCharacters (factor 0) data149 := by decide +kernel
def certificate149 : CheckedProposal 0 2 149 := ⟨data149,rfl,rfl,sharedCharacters,corners,checked149⟩

def data150 : Proposal := ⟨2,150,328391564621238,326681737753036,330101391489439,0,0⟩
theorem checked150 : AcceptsUsing corners sharedCharacters (factor 0) data150 := by decide +kernel
def certificate150 : CheckedProposal 0 2 150 := ⟨data150,rfl,rfl,sharedCharacters,corners,checked150⟩

def data151 : Proposal := ⟨2,151,326154021221325,324367754390366,327940288052285,0,0⟩
theorem checked151 : AcceptsUsing corners sharedCharacters (factor 0) data151 := by decide +kernel
def certificate151 : CheckedProposal 0 2 151 := ⟨data151,rfl,rfl,sharedCharacters,corners,checked151⟩

def data152 : Proposal := ⟨2,152,323817449234562,321954171073073,325680727396050,0,0⟩
theorem checked152 : AcceptsUsing corners sharedCharacters (factor 0) data152 := by decide +kernel
def certificate152 : CheckedProposal 0 2 152 := ⟨data152,rfl,rfl,sharedCharacters,corners,checked152⟩

def data153 : Proposal := ⟨2,153,321381033994807,319440151604103,323321916385511,0,0⟩
theorem checked153 : AcceptsUsing corners sharedCharacters (factor 0) data153 := by decide +kernel
def certificate153 : CheckedProposal 0 2 153 := ⟨data153,rfl,rfl,sharedCharacters,corners,checked153⟩

def data154 : Proposal := ⟨2,154,318843933259989,316824833488628,320863033031351,0,0⟩
theorem checked154 : AcceptsUsing corners sharedCharacters (factor 0) data154 := by decide +kernel
def certificate154 : CheckedProposal 0 2 154 := ⟨data154,rfl,rfl,sharedCharacters,corners,checked154⟩

def data155 : Proposal := ⟨2,155,316205279052987,314107330068416,318303228037559,0,0⟩
theorem checked155 : AcceptsUsing corners sharedCharacters (factor 0) data155 := by decide +kernel
def certificate155 : CheckedProposal 0 2 155 := ⟨data155,rfl,rfl,sharedCharacters,corners,checked155⟩

def data156 : Proposal := ⟨2,156,313464179925654,311286733131198,315641626720110,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 0) data156 := by decide +kernel
def certificate156 : CheckedProposal 0 2 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨2,157,310619723720049,308362116077151,312877331362947,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 0) data157 := by decide +kernel
def certificate157 : CheckedProposal 0 2 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨2,158,307670980912353,305332537737110,310009424087597,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 0) data158 := by decide +kernel
def certificate158 : CheckedProposal 0 2 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨2,159,304617008637878,302196475326199,307037541949558,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 0) data159 := by decide +kernel
def certificate159 : CheckedProposal 0 2 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 144
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate144
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 145
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate145
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 146
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate146
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 147
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate147
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 148
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate148
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 149
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate149
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 150
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate150
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 151
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate151
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 152
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate152
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 153
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate153
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 154
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate154
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 155
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate155
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 156
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate156
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 157
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate157
                            ·
                              by_cases h : k = 0 ∧ i = 2 ∧ j = 158
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate158
                              ·
                                by_cases h : k = 0 ∧ i = 2 ∧ j = 159
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate159
                                ·
                                  exact none

#print axioms checked144
#print axioms checked145
#print axioms checked146
#print axioms checked147
#print axioms checked148
#print axioms checked149
#print axioms checked150
#print axioms checked151
#print axioms checked152
#print axioms checked153
#print axioms checked154
#print axioms checked155
#print axioms checked156
#print axioms checked157
#print axioms checked158
#print axioms checked159

end ABG4.R42SlopeReplayLeaves.G256R002C09
