module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R009C09

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data144 : Proposal := ⟨9,144,334426434342820,332989838124555,335863030561086,0,0⟩
theorem checked144 : AcceptsUsing corners sharedCharacters (factor 0) data144 := by decide +kernel
def certificate144 : CheckedProposal 0 9 144 := ⟨data144,rfl,rfl,sharedCharacters,corners,checked144⟩

def data145 : Proposal := ⟨9,145,332444139387383,330933847994271,333954430780494,0,0⟩
theorem checked145 : AcceptsUsing corners sharedCharacters (factor 0) data145 := by decide +kernel
def certificate145 : CheckedProposal 0 9 145 := ⟨data145,rfl,rfl,sharedCharacters,corners,checked145⟩

def data146 : Proposal := ⟨9,146,330365273248148,328780826015199,331949720481098,0,0⟩
theorem checked146 : AcceptsUsing corners sharedCharacters (factor 0) data146 := by decide +kernel
def certificate146 : CheckedProposal 0 9 146 := ⟨data146,rfl,rfl,sharedCharacters,corners,checked146⟩

def data147 : Proposal := ⟨9,147,328189099714026,326530012450709,329848186977343,0,0⟩
theorem checked147 : AcceptsUsing corners sharedCharacters (factor 0) data147 := by decide +kernel
def certificate147 : CheckedProposal 0 9 147 := ⟨data147,rfl,rfl,sharedCharacters,corners,checked147⟩

def data148 : Proposal := ⟨9,148,325914851428208,324180617040373,327649085816042,0,0⟩
theorem checked148 : AcceptsUsing corners sharedCharacters (factor 0) data148 := by decide +kernel
def certificate148 : CheckedProposal 0 9 148 := ⟨data148,rfl,rfl,sharedCharacters,corners,checked148⟩

def data149 : Proposal := ⟨9,149,323541730811953,321731820095508,325351641528398,0,0⟩
theorem checked149 : AcceptsUsing corners sharedCharacters (factor 0) data149 := by decide +kernel
def certificate149 : CheckedProposal 0 9 149 := ⟨data149,rfl,rfl,sharedCharacters,corners,checked149⟩

def data150 : Proposal := ⟨9,150,321068911250486,319182773890009,322955048610963,0,0⟩
theorem checked150 : AcceptsUsing corners sharedCharacters (factor 0) data150 := by decide +kernel
def certificate150 : CheckedProposal 0 9 150 := ⟨data150,rfl,rfl,sharedCharacters,corners,checked150⟩

def data151 : Proposal := ⟨9,151,318495538590346,316532604401232,320458472779459,0,0⟩
theorem checked151 : AcceptsUsing corners sharedCharacters (factor 0) data151 := by decide +kernel
def certificate151 : CheckedProposal 0 9 151 := ⟨data151,rfl,rfl,sharedCharacters,corners,checked151⟩

def data152 : Proposal := ⟨9,152,315820733005541,313780413464540,317861052546542,0,0⟩
theorem checked152 : AcceptsUsing corners sharedCharacters (factor 0) data152 := by decide +kernel
def certificate152 : CheckedProposal 0 9 152 := ⟨data152,rfl,rfl,sharedCharacters,corners,checked152⟩

def data153 : Proposal := ⟨9,153,313043591299016,310925281415208,315161901182824,0,0⟩
theorem checked153 : AcceptsUsing corners sharedCharacters (factor 0) data153 := by decide +kernel
def certificate153 : CheckedProposal 0 9 153 := ⟨data153,rfl,rfl,sharedCharacters,corners,checked153⟩

def data154 : Proposal := ⟨9,154,310163189716497,307966270303079,312360109129915,0,0⟩
theorem checked154 : AcceptsUsing corners sharedCharacters (factor 0) data154 := by decide +kernel
def certificate154 : CheckedProposal 0 9 154 := ⟨data154,rfl,rfl,sharedCharacters,corners,checked154⟩

def data155 : Proposal := ⟨9,155,307178587361855,304902289146107,309454885577604,0,0⟩
theorem checked155 : AcceptsUsing corners sharedCharacters (factor 0) data155 := by decide +kernel
def certificate155 : CheckedProposal 0 9 155 := ⟨data155,rfl,rfl,sharedCharacters,corners,checked155⟩

def data156 : Proposal := ⟨9,156,304088830316888,301731805141233,306445855492544,0,0⟩
theorem checked156 : AcceptsUsing corners sharedCharacters (factor 0) data156 := by decide +kernel
def certificate156 : CheckedProposal 0 9 156 := ⟨data156,rfl,rfl,sharedCharacters,corners,checked156⟩

def data157 : Proposal := ⟨9,157,300892956584025,298454527192601,303331385975449,0,0⟩
theorem checked157 : AcceptsUsing corners sharedCharacters (factor 0) data157 := by decide +kernel
def certificate157 : CheckedProposal 0 9 157 := ⟨data157,rfl,rfl,sharedCharacters,corners,checked157⟩

def data158 : Proposal := ⟨9,158,297590001988035,295069491058311,300110512917758,0,0⟩
theorem checked158 : AcceptsUsing corners sharedCharacters (factor 0) data158 := by decide +kernel
def certificate158 : CheckedProposal 0 9 158 := ⟨data158,rfl,rfl,sharedCharacters,corners,checked158⟩

def data159 : Proposal := ⟨9,159,294179007192486,291575432454585,296782581930387,0,0⟩
theorem checked159 : AcceptsUsing corners sharedCharacters (factor 0) data159 := by decide +kernel
def certificate159 : CheckedProposal 0 9 159 := ⟨data159,rfl,rfl,sharedCharacters,corners,checked159⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 9 ∧ j = 144
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate144
  ·
    by_cases h : k = 0 ∧ i = 9 ∧ j = 145
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate145
    ·
      by_cases h : k = 0 ∧ i = 9 ∧ j = 146
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate146
      ·
        by_cases h : k = 0 ∧ i = 9 ∧ j = 147
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate147
        ·
          by_cases h : k = 0 ∧ i = 9 ∧ j = 148
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate148
          ·
            by_cases h : k = 0 ∧ i = 9 ∧ j = 149
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate149
            ·
              by_cases h : k = 0 ∧ i = 9 ∧ j = 150
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate150
              ·
                by_cases h : k = 0 ∧ i = 9 ∧ j = 151
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate151
                ·
                  by_cases h : k = 0 ∧ i = 9 ∧ j = 152
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate152
                  ·
                    by_cases h : k = 0 ∧ i = 9 ∧ j = 153
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate153
                    ·
                      by_cases h : k = 0 ∧ i = 9 ∧ j = 154
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate154
                      ·
                        by_cases h : k = 0 ∧ i = 9 ∧ j = 155
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate155
                        ·
                          by_cases h : k = 0 ∧ i = 9 ∧ j = 156
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate156
                          ·
                            by_cases h : k = 0 ∧ i = 9 ∧ j = 157
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate157
                            ·
                              by_cases h : k = 0 ∧ i = 9 ∧ j = 158
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate158
                              ·
                                by_cases h : k = 0 ∧ i = 9 ∧ j = 159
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

end ABG4.R42SlopeReplayLeaves.G256R009C09
