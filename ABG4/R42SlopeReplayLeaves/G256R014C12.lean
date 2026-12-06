module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R014C12

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data194 : Proposal := ⟨14,194,99812055490986,95469496966940,104154614015032,0,0⟩
theorem checked194 : AcceptsUsing corners sharedCharacters (factor 0) data194 := by decide +kernel
def certificate194 : CheckedProposal 0 14 194 := ⟨data194,rfl,rfl,sharedCharacters,corners,checked194⟩

def data195 : Proposal := ⟨14,195,93951689077793,89662126519347,98241251636239,0,0⟩
theorem checked195 : AcceptsUsing corners sharedCharacters (factor 0) data195 := by decide +kernel
def certificate195 : CheckedProposal 0 14 195 := ⟨data195,rfl,rfl,sharedCharacters,corners,checked195⟩

def data196 : Proposal := ⟨14,196,88149787835913,83916380128171,92383195543654,0,0⟩
theorem checked196 : AcceptsUsing corners sharedCharacters (factor 0) data196 := by decide +kernel
def certificate196 : CheckedProposal 0 14 196 := ⟨data196,rfl,rfl,sharedCharacters,corners,checked196⟩

def data197 : Proposal := ⟨14,197,82409414520756,78235209090369,86583619951143,0,0⟩
theorem checked197 : AcceptsUsing corners sharedCharacters (factor 0) data197 := by decide +kernel
def certificate197 : CheckedProposal 0 14 197 := ⟨data197,rfl,rfl,sharedCharacters,corners,checked197⟩

def data198 : Proposal := ⟨14,198,76733965184624,72622303336306,80845627032941,0,0⟩
theorem checked198 : AcceptsUsing corners sharedCharacters (factor 0) data198 := by decide +kernel
def certificate198 : CheckedProposal 0 14 198 := ⟨data198,rfl,rfl,sharedCharacters,corners,checked198⟩

def data199 : Proposal := ⟨14,199,71127821548592,67082816902695,75172826194490,0,0⟩
theorem checked199 : AcceptsUsing corners sharedCharacters (factor 0) data199 := by decide +kernel
def certificate199 : CheckedProposal 0 14 199 := ⟨data199,rfl,rfl,sharedCharacters,corners,checked199⟩

def data200 : Proposal := ⟨14,200,65597104070594,61624184253633,69570023887555,0,0⟩
theorem checked200 : AcceptsUsing corners sharedCharacters (factor 0) data200 := by decide +kernel
def certificate200 : CheckedProposal 0 14 200 := ⟨data200,rfl,rfl,sharedCharacters,corners,checked200⟩

def data201 : Proposal := ⟨14,201,60150511336904,56257007340739,64044015333069,0,0⟩
theorem checked201 : AcceptsUsing corners sharedCharacters (factor 0) data201 := by decide +kernel
def certificate201 : CheckedProposal 0 14 201 := ⟨data201,rfl,rfl,sharedCharacters,corners,checked201⟩

def data202 : Proposal := ⟨14,202,54800219101325,50995975056075,58604463146576,0,0⟩
theorem checked202 : AcceptsUsing corners sharedCharacters (factor 0) data202 := by decide +kernel
def certificate202 : CheckedProposal 0 14 202 := ⟨data202,rfl,rfl,sharedCharacters,corners,checked202⟩

def data203 : Proposal := ⟨14,203,49562788379155,45860743547598,53264833210712,0,0⟩
theorem checked203 : AcceptsUsing corners sharedCharacters (factor 0) data203 := by decide +kernel
def certificate203 : CheckedProposal 0 14 203 := ⟨data203,rfl,rfl,sharedCharacters,corners,checked203⟩

def data204 : Proposal := ⟨14,204,44459991575541,40876653468160,48043329682921,0,0⟩
theorem checked204 : AcceptsUsing corners sharedCharacters (factor 0) data204 := by decide +kernel
def certificate204 : CheckedProposal 0 14 204 := ⟨data204,rfl,rfl,sharedCharacters,corners,checked204⟩

def data205 : Proposal := ⟨14,205,39519406183463,36075089260781,42963723106145,0,0⟩
theorem checked205 : AcceptsUsing corners sharedCharacters (factor 0) data205 := by decide +kernel
def certificate205 : CheckedProposal 0 14 205 := ⟨data205,rfl,rfl,sharedCharacters,corners,checked205⟩

def data206 : Proposal := ⟨14,206,34774552333468,31493209069955,38055895596981,0,0⟩
theorem checked206 : AcceptsUsing corners sharedCharacters (factor 0) data206 := by decide +kernel
def certificate206 : CheckedProposal 0 14 206 := ⟨data206,rfl,rfl,sharedCharacters,corners,checked206⟩

def data207 : Proposal := ⟨14,207,30264284811228,27172727122726,33355842499729,0,0⟩
theorem checked207 : AcceptsUsing corners sharedCharacters (factor 0) data207 := by decide +kernel
def certificate207 : CheckedProposal 0 14 207 := ⟨data207,rfl,rfl,sharedCharacters,corners,checked207⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 14 ∧ j = 194
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate194
  ·
    by_cases h : k = 0 ∧ i = 14 ∧ j = 195
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate195
    ·
      by_cases h : k = 0 ∧ i = 14 ∧ j = 196
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate196
      ·
        by_cases h : k = 0 ∧ i = 14 ∧ j = 197
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate197
        ·
          by_cases h : k = 0 ∧ i = 14 ∧ j = 198
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate198
          ·
            by_cases h : k = 0 ∧ i = 14 ∧ j = 199
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate199
            ·
              by_cases h : k = 0 ∧ i = 14 ∧ j = 200
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate200
              ·
                by_cases h : k = 0 ∧ i = 14 ∧ j = 201
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate201
                ·
                  by_cases h : k = 0 ∧ i = 14 ∧ j = 202
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate202
                  ·
                    by_cases h : k = 0 ∧ i = 14 ∧ j = 203
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate203
                    ·
                      by_cases h : k = 0 ∧ i = 14 ∧ j = 204
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate204
                      ·
                        by_cases h : k = 0 ∧ i = 14 ∧ j = 205
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate205
                        ·
                          by_cases h : k = 0 ∧ i = 14 ∧ j = 206
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate206
                          ·
                            by_cases h : k = 0 ∧ i = 14 ∧ j = 207
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate207
                            ·
                              exact none

#print axioms checked194
#print axioms checked195
#print axioms checked196
#print axioms checked197
#print axioms checked198
#print axioms checked199
#print axioms checked200
#print axioms checked201
#print axioms checked202
#print axioms checked203
#print axioms checked204
#print axioms checked205
#print axioms checked206
#print axioms checked207

end ABG4.R42SlopeReplayLeaves.G256R014C12
