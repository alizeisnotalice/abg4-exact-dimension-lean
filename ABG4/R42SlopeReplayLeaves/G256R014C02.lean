module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R014C02

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data32 : Proposal := ⟨14,32,24032095152291,20288026232562,27776164072021,0,0⟩
theorem checked32 : AcceptsUsing corners sharedCharacters (factor 0) data32 := by decide +kernel
def certificate32 : CheckedProposal 0 14 32 := ⟨data32,rfl,rfl,sharedCharacters,corners,checked32⟩

def data33 : Proposal := ⟨14,33,28110339700131,24105416875128,32115262525134,0,0⟩
theorem checked33 : AcceptsUsing corners sharedCharacters (factor 0) data33 := by decide +kernel
def certificate33 : CheckedProposal 0 14 33 := ⟨data33,rfl,rfl,sharedCharacters,corners,checked33⟩

def data34 : Proposal := ⟨14,34,32487495433875,28264849371697,36710141496053,0,0⟩
theorem checked34 : AcceptsUsing corners sharedCharacters (factor 0) data34 := by decide +kernel
def certificate34 : CheckedProposal 0 14 34 := ⟨data34,rfl,rfl,sharedCharacters,corners,checked34⟩

def data35 : Proposal := ⟨14,35,37120195812854,32720731778694,41519659847015,0,0⟩
theorem checked35 : AcceptsUsing corners sharedCharacters (factor 0) data35 := by decide +kernel
def certificate35 : CheckedProposal 0 14 35 := ⟨data35,rfl,rfl,sharedCharacters,corners,checked35⟩

def data36 : Proposal := ⟨14,36,41967464011017,37427414273431,46507513748603,0,0⟩
theorem checked36 : AcceptsUsing corners sharedCharacters (factor 0) data36 := by decide +kernel
def certificate36 : CheckedProposal 0 14 36 := ⟨data36,rfl,rfl,sharedCharacters,corners,checked36⟩

def data37 : Proposal := ⟨14,37,46992977690744,42342661888720,51643293492767,0,0⟩
theorem checked37 : AcceptsUsing corners sharedCharacters (factor 0) data37 := by decide +kernel
def certificate37 : CheckedProposal 0 14 37 := ⟨data37,rfl,rfl,sharedCharacters,corners,checked37⟩

def data38 : Proposal := ⟨14,38,52166165974269,47429714044682,56902617903855,0,0⟩
theorem checked38 : AcceptsUsing corners sharedCharacters (factor 0) data38 := by decide +kernel
def certificate38 : CheckedProposal 0 14 38 := ⟨data38,rfl,rfl,sharedCharacters,corners,checked38⟩

def data39 : Proposal := ⟨14,39,57462405748196,52658127232373,62266684264019,0,0⟩
theorem checked39 : AcceptsUsing corners sharedCharacters (factor 0) data39 := by decide +kernel
def certificate39 : CheckedProposal 0 14 39 := ⟨data39,rfl,rfl,sharedCharacters,corners,checked39⟩

def data40 : Proposal := ⟨14,40,62862623388669,58003742457720,67721504319617,0,0⟩
theorem checked40 : AcceptsUsing corners sharedCharacters (factor 0) data40 := by decide +kernel
def certificate40 : CheckedProposal 0 14 40 := ⟨data40,rfl,rfl,sharedCharacters,corners,checked40⟩

def data41 : Proposal := ⟨14,41,68352561637691,63448112877058,73257010398323,0,0⟩
theorem checked41 : AcceptsUsing corners sharedCharacters (factor 0) data41 := by decide +kernel
def certificate41 : CheckedProposal 0 14 41 := ⟨data41,rfl,rfl,sharedCharacters,corners,checked41⟩

def data42 : Proposal := ⟨14,42,73921897839262,68977652602518,78866143076005,0,0⟩
theorem checked42 : AcceptsUsing corners sharedCharacters (factor 0) data42 := by decide +kernel
def certificate42 : CheckedProposal 0 14 42 := ⟨data42,rfl,rfl,sharedCharacters,corners,checked42⟩

def data43 : Proposal := ⟨14,43,79563331959340,74582681999835,84543981918845,0,0⟩
theorem checked43 : AcceptsUsing corners sharedCharacters (factor 0) data43 := by decide +kernel
def certificate43 : CheckedProposal 0 14 43 := ⟨data43,rfl,rfl,sharedCharacters,corners,checked43⟩

def data44 : Proposal := ⟨14,44,85271712873991,80256474665753,90286951082230,0,0⟩
theorem checked44 : AcceptsUsing corners sharedCharacters (factor 0) data44 := by decide +kernel
def certificate44 : CheckedProposal 0 14 44 := ⟨data44,rfl,rfl,sharedCharacters,corners,checked44⟩

def data45 : Proposal := ⟨14,45,91043239786411,85994363369060,96092116203762,0,0⟩
theorem checked45 : AcceptsUsing corners sharedCharacters (factor 0) data45 := by decide +kernel
def certificate45 : CheckedProposal 0 14 45 := ⟨data45,rfl,rfl,sharedCharacters,corners,checked45⟩

def data46 : Proposal := ⟨14,46,96874758162318,91792933845417,101956582479220,0,0⟩
theorem checked46 : AcceptsUsing corners sharedCharacters (factor 0) data46 := by decide +kernel
def certificate46 : CheckedProposal 0 14 46 := ⟨data46,rfl,rfl,sharedCharacters,corners,checked46⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 14 ∧ j = 32
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate32
  ·
    by_cases h : k = 0 ∧ i = 14 ∧ j = 33
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate33
    ·
      by_cases h : k = 0 ∧ i = 14 ∧ j = 34
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate34
      ·
        by_cases h : k = 0 ∧ i = 14 ∧ j = 35
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate35
        ·
          by_cases h : k = 0 ∧ i = 14 ∧ j = 36
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate36
          ·
            by_cases h : k = 0 ∧ i = 14 ∧ j = 37
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate37
            ·
              by_cases h : k = 0 ∧ i = 14 ∧ j = 38
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate38
              ·
                by_cases h : k = 0 ∧ i = 14 ∧ j = 39
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate39
                ·
                  by_cases h : k = 0 ∧ i = 14 ∧ j = 40
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate40
                  ·
                    by_cases h : k = 0 ∧ i = 14 ∧ j = 41
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate41
                    ·
                      by_cases h : k = 0 ∧ i = 14 ∧ j = 42
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate42
                      ·
                        by_cases h : k = 0 ∧ i = 14 ∧ j = 43
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate43
                        ·
                          by_cases h : k = 0 ∧ i = 14 ∧ j = 44
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate44
                          ·
                            by_cases h : k = 0 ∧ i = 14 ∧ j = 45
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate45
                            ·
                              by_cases h : k = 0 ∧ i = 14 ∧ j = 46
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate46
                              ·
                                exact none

#print axioms checked32
#print axioms checked33
#print axioms checked34
#print axioms checked35
#print axioms checked36
#print axioms checked37
#print axioms checked38
#print axioms checked39
#print axioms checked40
#print axioms checked41
#print axioms checked42
#print axioms checked43
#print axioms checked44
#print axioms checked45
#print axioms checked46

end ABG4.R42SlopeReplayLeaves.G256R014C02
