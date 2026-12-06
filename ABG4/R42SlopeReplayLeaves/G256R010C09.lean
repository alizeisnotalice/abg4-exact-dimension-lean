module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R010C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data144 : Proposal := ⟨10,144,333655419694566,332195051487567,335115787901564,0,0⟩
theorem checked144 : AcceptsUsing corners sharedCharacters (factor 0) data144 := by decide +kernel
def certificate144 : CheckedProposal 0 10 144 := ⟨data144,rfl,rfl,sharedCharacters,corners,checked144⟩

def data145 : Proposal := ⟨10,145,331627686501853,330093657199384,333161715804321,0,0⟩
theorem checked145 : AcceptsUsing corners sharedCharacters (factor 0) data145 := by decide +kernel
def certificate145 : CheckedProposal 0 10 145 := ⟨data145,rfl,rfl,sharedCharacters,corners,checked145⟩

def data146 : Proposal := ⟨10,146,329503154340716,327895000364078,331111308317353,0,0⟩
theorem checked146 : AcceptsUsing corners sharedCharacters (factor 0) data146 := by decide +kernel
def certificate146 : CheckedProposal 0 10 146 := ⟨data146,rfl,rfl,sharedCharacters,corners,checked146⟩

def data147 : Proposal := ⟨10,147,327281072506793,325598307116825,328963837896761,0,0⟩
theorem checked147 : AcceptsUsing corners sharedCharacters (factor 0) data147 := by decide +kernel
def certificate147 : CheckedProposal 0 10 147 := ⟨data147,rfl,rfl,sharedCharacters,corners,checked147⟩

def data148 : Proposal := ⟨10,148,324960659500098,323202773483216,326718545516979,0,0⟩
theorem checked148 : AcceptsUsing corners sharedCharacters (factor 0) data148 := by decide +kernel
def certificate148 : CheckedProposal 0 10 148 := ⟨data148,rfl,rfl,sharedCharacters,corners,checked148⟩

def data149 : Proposal := ⟨10,149,322541104046096,320707566584261,324374641507931,0,0⟩
theorem checked149 : AcceptsUsing corners sharedCharacters (factor 0) data149 := by decide +kernel
def certificate149 : CheckedProposal 0 10 149 := ⟨data149,rfl,rfl,sharedCharacters,corners,checked149⟩

def data150 : Proposal := ⟨10,150,320021566398590,318111826158463,321931306638716,0,0⟩
theorem checked150 : AcceptsUsing corners sharedCharacters (factor 0) data150 := by decide +kernel
def certificate150 : CheckedProposal 0 10 150 := ⟨data150,rfl,rfl,sharedCharacters,corners,checked150⟩

def data151 : Proposal := ⟨10,151,317401179977086,315414666459392,319387693494779,0,0⟩
theorem checked151 : AcceptsUsing corners sharedCharacters (factor 0) data151 := by decide +kernel
def certificate151 : CheckedProposal 0 10 151 := ⟨data151,rfl,rfl,sharedCharacters,corners,checked151⟩

def data152 : Proposal := ⟨10,152,314679053399862,312615178596630,316742928203093,0,0⟩
theorem checked152 : AcceptsUsing corners sharedCharacters (factor 0) data152 := by decide +kernel
def certificate152 : CheckedProposal 0 10 152 := ⟨data152,rfl,rfl,sharedCharacters,corners,checked152⟩

def data153 : Proposal := ⟨10,153,311854272983734,309712433398775,313996112568692,0,0⟩
theorem checked153 : AcceptsUsing corners sharedCharacters (factor 0) data153 := by decide +kernel
def certificate153 : CheckedProposal 0 10 153 := ⟨data153,rfl,rfl,sharedCharacters,corners,checked153⟩

def data154 : Proposal := ⟨10,154,308925905792777,306705484889542,311146326696012,0,0⟩
theorem checked154 : AcceptsUsing corners sharedCharacters (factor 0) data154 := by decide +kernel
def certificate154 : CheckedProposal 0 10 154 := ⟨data154,rfl,rfl,sharedCharacters,corners,checked154⟩

def data155 : Proposal := ⟨10,155,305893003331138,303592812361725,308193194300550,0,0⟩
theorem checked155 : AcceptsUsing corners sharedCharacters (factor 0) data155 := by decide +kernel
def certificate155 : CheckedProposal 0 10 155 := ⟨data155,rfl,rfl,sharedCharacters,corners,checked155⟩

def data156 : Proposal := ⟨10,156,302754605989703,300373709227007,305135502752398,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 0) data156 := by decide +kernel
def certificate156 : CheckedProposal 0 10 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨10,157,299509748372997,297047475727341,301972021018653,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 0) data157 := by decide +kernel
def certificate157 : CheckedProposal 0 10 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨10,158,296157465651343,293613149197374,298701782105311,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 0) data158 := by decide +kernel
def certificate158 : CheckedProposal 0 10 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨10,159,292696801104098,290068460568354,295325141639841,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 0) data159 := by decide +kernel
def certificate159 : CheckedProposal 0 10 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 10 ∧ j = 144
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate144
  ·
    by_cases h : k = 0 ∧ i = 10 ∧ j = 145
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate145
    ·
      by_cases h : k = 0 ∧ i = 10 ∧ j = 146
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate146
      ·
        by_cases h : k = 0 ∧ i = 10 ∧ j = 147
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate147
        ·
          by_cases h : k = 0 ∧ i = 10 ∧ j = 148
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate148
          ·
            by_cases h : k = 0 ∧ i = 10 ∧ j = 149
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate149
            ·
              by_cases h : k = 0 ∧ i = 10 ∧ j = 150
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate150
              ·
                by_cases h : k = 0 ∧ i = 10 ∧ j = 151
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate151
                ·
                  by_cases h : k = 0 ∧ i = 10 ∧ j = 152
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate152
                  ·
                    by_cases h : k = 0 ∧ i = 10 ∧ j = 153
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate153
                    ·
                      by_cases h : k = 0 ∧ i = 10 ∧ j = 154
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate154
                      ·
                        by_cases h : k = 0 ∧ i = 10 ∧ j = 155
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate155
                        ·
                          by_cases h : k = 0 ∧ i = 10 ∧ j = 156
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate156
                          ·
                            by_cases h : k = 0 ∧ i = 10 ∧ j = 157
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate157
                            ·
                              by_cases h : k = 0 ∧ i = 10 ∧ j = 158
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate158
                              ·
                                by_cases h : k = 0 ∧ i = 10 ∧ j = 159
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

end ABG4.R42SlopeReplayLeaves.G256R010C09
