module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R008C02

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data32 : Proposal := ⟨8,32,10871029666811,8662515663641,13079543669982,0,0⟩
theorem checked32 : AcceptsUsing corners sharedCharacters (factor 0) data32 := by decide +kernel
def certificate32 : CheckedProposal 0 8 32 := ⟨data32,rfl,rfl,sharedCharacters,corners,checked32⟩

def data33 : Proposal := ⟨8,33,13436536109875,10837943035911,16035129183838,0,0⟩
theorem checked33 : AcceptsUsing corners sharedCharacters (factor 0) data33 := by decide +kernel
def certificate33 : CheckedProposal 0 8 33 := ⟨data33,rfl,rfl,sharedCharacters,corners,checked33⟩

def data34 : Proposal := ⟨8,34,16459360620547,13479384822643,19439336418451,0,0⟩
theorem checked34 : AcceptsUsing corners sharedCharacters (factor 0) data34 := by decide +kernel
def certificate34 : CheckedProposal 0 8 34 := ⟨data34,rfl,rfl,sharedCharacters,corners,checked34⟩

def data35 : Proposal := ⟨8,35,19927016590235,16590217861994,23263815318475,0,0⟩
theorem checked35 : AcceptsUsing corners sharedCharacters (factor 0) data35 := by decide +kernel
def certificate35 : CheckedProposal 0 8 35 := ⟨data35,rfl,rfl,sharedCharacters,corners,checked35⟩

def data36 : Proposal := ⟨8,36,23809680730309,20153039856217,27466321604401,0,0⟩
theorem checked36 : AcceptsUsing corners sharedCharacters (factor 0) data36 := by decide +kernel
def certificate36 : CheckedProposal 0 8 36 := ⟨data36,rfl,rfl,sharedCharacters,corners,checked36⟩

def data37 : Proposal := ⟨8,37,28064717030027,24132584545832,31996849514223,0,0⟩
theorem checked37 : AcceptsUsing corners sharedCharacters (factor 0) data37 := by decide +kernel
def certificate37 : CheckedProposal 0 8 37 := ⟨data37,rfl,rfl,sharedCharacters,corners,checked37⟩

def data38 : Proposal := ⟨8,38,32642516115557,28481346449440,36803685781675,0,0⟩
theorem checked38 : AcceptsUsing corners sharedCharacters (factor 0) data38 := by decide +kernel
def certificate38 : CheckedProposal 0 8 38 := ⟨data38,rfl,rfl,sharedCharacters,corners,checked38⟩

def data39 : Proposal := ⟨8,39,37492134356432,33146148316794,41838120396070,0,0⟩
theorem checked39 : AcceptsUsing corners sharedCharacters (factor 0) data39 := by decide +kernel
def certificate39 : CheckedProposal 0 8 39 := ⟨data39,rfl,rfl,sharedCharacters,corners,checked39⟩

def data40 : Proposal := ⟨8,40,42565671668053,38073995019252,47057348316853,0,0⟩
theorem checked40 : AcceptsUsing corners sharedCharacters (factor 0) data40 := by decide +kernel
def certificate40 : CheckedProposal 0 8 40 := ⟨data40,rfl,rfl,sharedCharacters,corners,checked40⟩

def data41 : Proposal := ⟨8,41,47820998489963,43216267812474,52425729167453,0,0⟩
theorem checked41 : AcceptsUsing corners sharedCharacters (factor 0) data41 := by decide +kernel
def certificate41 : CheckedProposal 0 8 41 := ⟨data41,rfl,rfl,sharedCharacters,corners,checked41⟩

def data42 : Proposal := ⟨8,42,53222970007433,48531080738291,57914859276576,0,0⟩
theorem checked42 : AcceptsUsing corners sharedCharacters (factor 0) data42 := by decide +kernel
def certificate42 : CheckedProposal 0 8 42 := ⟨data42,rfl,rfl,sharedCharacters,corners,checked42⟩

def data43 : Proposal := ⟨8,43,58743519090556,53984110387084,63502927794027,0,0⟩
theorem checked43 : AcceptsUsing corners sharedCharacters (factor 0) data43 := by decide +kernel
def certificate43 : CheckedProposal 0 8 43 := ⟨data43,rfl,rfl,sharedCharacters,corners,checked43⟩

def data44 : Proposal := ⟨8,44,64361050800030,59548380207985,69173721392075,0,0⟩
theorem checked44 : AcceptsUsing corners sharedCharacters (factor 0) data44 := by decide +kernel
def certificate44 : CheckedProposal 0 8 44 := ⟨data44,rfl,rfl,sharedCharacters,corners,checked44⟩

def data45 : Proposal := ⟨8,45,70059479474044,65203444392717,74915514555370,0,0⟩
theorem checked45 : AcceptsUsing corners sharedCharacters (factor 0) data45 := by decide +kernel
def certificate45 : CheckedProposal 0 8 45 := ⟨data45,rfl,rfl,sharedCharacters,corners,checked45⟩

def data46 : Proposal := ⟨8,46,75827139919158,70934299189956,80719980648361,0,0⟩
theorem checked46 : AcceptsUsing corners sharedCharacters (factor 0) data46 := by decide +kernel
def certificate46 : CheckedProposal 0 8 46 := ⟨data46,rfl,rfl,sharedCharacters,corners,checked46⟩

def data47 : Proposal := ⟨8,47,81655710566398,76730229225257,86581191907539,0,0⟩
theorem checked47 : AcceptsUsing corners sharedCharacters (factor 0) data47 := by decide +kernel
def certificate47 : CheckedProposal 0 8 47 := ⟨data47,rfl,rfl,sharedCharacters,corners,checked47⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 8 ∧ j = 32
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate32
  ·
    by_cases h : k = 0 ∧ i = 8 ∧ j = 33
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate33
    ·
      by_cases h : k = 0 ∧ i = 8 ∧ j = 34
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate34
      ·
        by_cases h : k = 0 ∧ i = 8 ∧ j = 35
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate35
        ·
          by_cases h : k = 0 ∧ i = 8 ∧ j = 36
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate36
          ·
            by_cases h : k = 0 ∧ i = 8 ∧ j = 37
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate37
            ·
              by_cases h : k = 0 ∧ i = 8 ∧ j = 38
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate38
              ·
                by_cases h : k = 0 ∧ i = 8 ∧ j = 39
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate39
                ·
                  by_cases h : k = 0 ∧ i = 8 ∧ j = 40
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate40
                  ·
                    by_cases h : k = 0 ∧ i = 8 ∧ j = 41
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate41
                    ·
                      by_cases h : k = 0 ∧ i = 8 ∧ j = 42
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate42
                      ·
                        by_cases h : k = 0 ∧ i = 8 ∧ j = 43
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate43
                        ·
                          by_cases h : k = 0 ∧ i = 8 ∧ j = 44
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate44
                          ·
                            by_cases h : k = 0 ∧ i = 8 ∧ j = 45
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate45
                            ·
                              by_cases h : k = 0 ∧ i = 8 ∧ j = 46
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate46
                              ·
                                by_cases h : k = 0 ∧ i = 8 ∧ j = 47
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate47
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
#print axioms checked47

end ABG4.R42SlopeReplayLeaves.G256R008C02
