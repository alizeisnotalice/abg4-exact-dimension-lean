module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R006C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data144 : Proposal := ⟨6,144,336732733335577,335369419012972,338096047658181,0,0⟩
theorem checked144 : AcceptsUsing corners sharedCharacters (factor 0) data144 := by decide +kernel
def certificate144 : CheckedProposal 0 6 144 := ⟨data144,rfl,rfl,sharedCharacters,corners,checked144⟩

def data145 : Proposal := ⟨6,145,334888094414152,333451082458027,336325106370276,0,0⟩
theorem checked145 : AcceptsUsing corners sharedCharacters (factor 0) data145 := by decide +kernel
def certificate145 : CheckedProposal 0 6 145 := ⟨data145,rfl,rfl,sharedCharacters,corners,checked145⟩

def data146 : Proposal := ⟨6,146,332947614093415,331436455982420,334458772204409,0,0⟩
theorem checked146 : AcceptsUsing corners sharedCharacters (factor 0) data146 := by decide +kernel
def certificate146 : CheckedProposal 0 6 146 := ⟨data146,rfl,rfl,sharedCharacters,corners,checked146⟩

def data147 : Proposal := ⟨6,147,330910601540920,329324824362269,332496378719571,0,0⟩
theorem checked147 : AcceptsUsing corners sharedCharacters (factor 0) data147 := by decide +kernel
def certificate147 : CheckedProposal 0 6 147 := ⟨data147,rfl,rfl,sharedCharacters,corners,checked147⟩

def data148 : Proposal := ⟨6,148,328776333922067,327115440824630,330437227019505,0,0⟩
theorem checked148 : AcceptsUsing corners sharedCharacters (factor 0) data148 := by decide +kernel
def certificate148 : CheckedProposal 0 6 148 := ⟨data148,rfl,rfl,sharedCharacters,corners,checked148⟩

def data149 : Proposal := ⟨6,149,326544057063065,324807527849256,328280586276875,0,0⟩
theorem checked149 : AcceptsUsing corners sharedCharacters (factor 0) data149 := by decide +kernel
def certificate149 : CheckedProposal 0 6 149 := ⟨data149,rfl,rfl,sharedCharacters,corners,checked149⟩

def data150 : Proposal := ⟨6,150,324212986322529,322400278206535,326025694438524,0,0⟩
theorem checked150 : AcceptsUsing corners sharedCharacters (factor 0) data150 := by decide +kernel
def certificate150 : CheckedProposal 0 6 150 := ⟨data150,rfl,rfl,sharedCharacters,corners,checked150⟩

def data151 : Proposal := ⟨6,151,321782307712079,319892856276476,323671759147682,0,0⟩
theorem checked151 : AcceptsUsing corners sharedCharacters (factor 0) data151 := by decide +kernel
def certificate151 : CheckedProposal 0 6 151 := ⟨data151,rfl,rfl,sharedCharacters,corners,checked151⟩

def data152 : Proposal := ⟨6,152,319251179312843,317284399700818,321217958924868,0,0⟩
theorem checked152 : AcceptsUsing corners sharedCharacters (factor 0) data152 := by decide +kernel
def certificate152 : CheckedProposal 0 6 152 := ⟨data152,rfl,rfl,sharedCharacters,corners,checked152⟩

def data153 : Proposal := ⟨6,153,316618733042305,314574021428687,318663444655922,0,0⟩
theorem checked153 : AcceptsUsing corners sharedCharacters (factor 0) data153 := by decide +kernel
def certificate153 : CheckedProposal 0 6 153 := ⟨data153,rfl,rfl,sharedCharacters,corners,checked153⟩

def data154 : Proposal := ⟨6,154,313884076834581,311760812225758,316007341443403,0,0⟩
theorem checked154 : AcceptsUsing corners sharedCharacters (factor 0) data154 := by decide +kernel
def certificate154 : CheckedProposal 0 6 154 := ⟨data154,rfl,rfl,sharedCharacters,corners,checked154⟩

def data155 : Proposal := ⟨6,155,311046297307170,308843843727855,313248750886484,0,0⟩
theorem checked155 : AcceptsUsing corners sharedCharacters (factor 0) data155 := by decide +kernel
def certificate155 : CheckedProposal 0 6 155 := ⟨data155,rfl,rfl,sharedCharacters,corners,checked155⟩

def data156 : Proposal := ⟨6,156,308104462998568,305822172132401,310386753864735,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 0) data156 := by decide +kernel
def certificate156 : CheckedProposal 0 6 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨6,157,305057628274091,302694287932385,307420968615797,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 0) data157 := by decide +kernel
def certificate157 : CheckedProposal 0 6 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨6,158,301904838011897,299459473893899,304350202129895,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 0) data158 := by decide +kernel
def certificate158 : CheckedProposal 0 6 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨6,159,298645133197730,296117047263799,301173219131662,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 0) data159 := by decide +kernel
def certificate159 : CheckedProposal 0 6 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 6 ∧ j = 144
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate144
  ·
    by_cases h : k = 0 ∧ i = 6 ∧ j = 145
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate145
    ·
      by_cases h : k = 0 ∧ i = 6 ∧ j = 146
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate146
      ·
        by_cases h : k = 0 ∧ i = 6 ∧ j = 147
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate147
        ·
          by_cases h : k = 0 ∧ i = 6 ∧ j = 148
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate148
          ·
            by_cases h : k = 0 ∧ i = 6 ∧ j = 149
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate149
            ·
              by_cases h : k = 0 ∧ i = 6 ∧ j = 150
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate150
              ·
                by_cases h : k = 0 ∧ i = 6 ∧ j = 151
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate151
                ·
                  by_cases h : k = 0 ∧ i = 6 ∧ j = 152
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate152
                  ·
                    by_cases h : k = 0 ∧ i = 6 ∧ j = 153
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate153
                    ·
                      by_cases h : k = 0 ∧ i = 6 ∧ j = 154
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate154
                      ·
                        by_cases h : k = 0 ∧ i = 6 ∧ j = 155
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate155
                        ·
                          by_cases h : k = 0 ∧ i = 6 ∧ j = 156
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate156
                          ·
                            by_cases h : k = 0 ∧ i = 6 ∧ j = 157
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate157
                            ·
                              by_cases h : k = 0 ∧ i = 6 ∧ j = 158
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate158
                              ·
                                by_cases h : k = 0 ∧ i = 6 ∧ j = 159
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

end ABG4.R42SlopeReplayLeaves.G256R006C09
