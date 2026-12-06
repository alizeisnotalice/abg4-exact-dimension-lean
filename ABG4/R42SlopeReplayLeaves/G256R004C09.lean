module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R004C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data144 : Proposal := ⟨4,144,338261054555715,336947996754209,339574112357221,0,0⟩
theorem checked144 : AcceptsUsing corners sharedCharacters (factor 0) data144 := by decide +kernel
def certificate144 : CheckedProposal 0 4 144 := ⟨data144,rfl,rfl,sharedCharacters,corners,checked144⟩

def data145 : Proposal := ⟨4,145,336509078638638,335122393329205,337895763948071,0,0⟩
theorem checked145 : AcceptsUsing corners sharedCharacters (factor 0) data145 := by decide +kernel
def certificate145 : CheckedProposal 0 4 145 := ⟨data145,rfl,rfl,sharedCharacters,corners,checked145⟩

def data146 : Proposal := ⟨4,146,334661779695457,333201028601019,336122530789895,0,0⟩
theorem checked146 : AcceptsUsing corners sharedCharacters (factor 0) data146 := by decide +kernel
def certificate146 : CheckedProposal 0 4 146 := ⟨data146,rfl,rfl,sharedCharacters,corners,checked146⟩

def data147 : Proposal := ⟨4,147,332718498356752,331183218379768,334253778333736,0,0⟩
theorem checked147 : AcceptsUsing corners sharedCharacters (factor 0) data147 := by decide +kernel
def certificate147 : CheckedProposal 0 4 147 := ⟨data147,rfl,rfl,sharedCharacters,corners,checked147⟩

def data148 : Proposal := ⟨4,148,330678542818001,329068246397081,332288839238920,0,0⟩
theorem checked148 : AcceptsUsing corners sharedCharacters (factor 0) data148 := by decide +kernel
def certificate148 : CheckedProposal 0 4 148 := ⟨data148,rfl,rfl,sharedCharacters,corners,checked148⟩

def data149 : Proposal := ⟨4,149,328541189352042,326855364937954,330227013766130,0,0⟩
theorem checked149 : AcceptsUsing corners sharedCharacters (factor 0) data149 := by decide +kernel
def certificate149 : CheckedProposal 0 4 149 := ⟨data149,rfl,rfl,sharedCharacters,corners,checked149⟩

def data150 : Proposal := ⟨4,150,326305682998788,324543795674102,328067570323474,0,0⟩
theorem checked150 : AcceptsUsing corners sharedCharacters (factor 0) data150 := by decide +kernel
def certificate150 : CheckedProposal 0 4 150 := ⟨data150,rfl,rfl,sharedCharacters,corners,checked150⟩

def data151 : Proposal := ⟨4,151,323971238467321,322132730737915,325809746196728,0,0⟩
theorem checked151 : AcceptsUsing corners sharedCharacters (factor 0) data151 := by decide +kernel
def certificate151 : CheckedProposal 0 4 151 := ⟨data151,rfl,rfl,sharedCharacters,corners,checked151⟩

def data152 : Proposal := ⟨4,152,321537041291231,319621334082416,323452748500046,0,0⟩
theorem checked152 : AcceptsUsing corners sharedCharacters (factor 0) data152 := by decide +kernel
def certificate152 : CheckedProposal 0 4 152 := ⟨data152,rfl,rfl,sharedCharacters,corners,checked152⟩

def data153 : Proposal := ⟨4,153,319002249284603,317008743179906,320995755389300,0,0⟩
theorem checked153 : AcceptsUsing corners sharedCharacters (factor 0) data153 := by decide +kernel
def certificate153 : CheckedProposal 0 4 153 := ⟨data153,rfl,rfl,sharedCharacters,corners,checked153⟩

def data154 : Proposal := ⟨4,154,316365994353658,314294071120348,318437917586968,0,0⟩
theorem checked154 : AcceptsUsing corners sharedCharacters (factor 0) data154 := by decide +kernel
def certificate154 : CheckedProposal 0 4 154 := ⟨data154,rfl,rfl,sharedCharacters,corners,checked154⟩

def data155 : Proposal := ⟨4,155,313627384727732,311476409180146,315778360275319,0,0⟩
theorem checked155 : AcceptsUsing corners sharedCharacters (factor 0) data155 := by decide +kernel
def certificate155 : CheckedProposal 0 4 155 := ⟨data155,rfl,rfl,sharedCharacters,corners,checked155⟩

def data156 : Proposal := ⟨4,156,310785507683272,308554829942951,313016185423593,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 0) data156 := by decide +kernel
def certificate156 : CheckedProposal 0 4 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨4,157,307839432845902,305528391066652,310150474625152,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 0) data157 := by decide +kernel
def certificate157 : CheckedProposal 0 4 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨4,158,304788216168564,302395580025611,307180852311517,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 0) data158 := by decide +kernel
def certificate158 : CheckedProposal 0 4 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨4,159,301630904698390,299155691617096,304106117779684,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 0) data159 := by decide +kernel
def certificate159 : CheckedProposal 0 4 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 4 ∧ j = 144
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate144
  ·
    by_cases h : k = 0 ∧ i = 4 ∧ j = 145
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate145
    ·
      by_cases h : k = 0 ∧ i = 4 ∧ j = 146
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate146
      ·
        by_cases h : k = 0 ∧ i = 4 ∧ j = 147
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate147
        ·
          by_cases h : k = 0 ∧ i = 4 ∧ j = 148
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate148
          ·
            by_cases h : k = 0 ∧ i = 4 ∧ j = 149
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate149
            ·
              by_cases h : k = 0 ∧ i = 4 ∧ j = 150
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate150
              ·
                by_cases h : k = 0 ∧ i = 4 ∧ j = 151
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate151
                ·
                  by_cases h : k = 0 ∧ i = 4 ∧ j = 152
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate152
                  ·
                    by_cases h : k = 0 ∧ i = 4 ∧ j = 153
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate153
                    ·
                      by_cases h : k = 0 ∧ i = 4 ∧ j = 154
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate154
                      ·
                        by_cases h : k = 0 ∧ i = 4 ∧ j = 155
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate155
                        ·
                          by_cases h : k = 0 ∧ i = 4 ∧ j = 156
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate156
                          ·
                            by_cases h : k = 0 ∧ i = 4 ∧ j = 157
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate157
                            ·
                              by_cases h : k = 0 ∧ i = 4 ∧ j = 158
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate158
                              ·
                                by_cases h : k = 0 ∧ i = 4 ∧ j = 159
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

end ABG4.R42SlopeReplayLeaves.G256R004C09
