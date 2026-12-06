module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R012C06

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data96 : Proposal := ⟨12,96,326635460141990,324657614236577,328613306047403,0,0⟩
theorem checked96 : AcceptsUsing corners sharedCharacters (factor 0) data96 := by decide +kernel
def certificate96 : CheckedProposal 0 12 96 := ⟨data96,rfl,rfl,sharedCharacters,corners,checked96⟩

def data97 : Proposal := ⟨12,97,328899373230261,326999914301309,330798832159213,0,0⟩
theorem checked97 : AcceptsUsing corners sharedCharacters (factor 0) data97 := by decide +kernel
def certificate97 : CheckedProposal 0 12 97 := ⟨data97,rfl,rfl,sharedCharacters,corners,checked97⟩

def data98 : Proposal := ⟨12,98,331065674940948,329243937826125,332887412055770,0,0⟩
theorem checked98 : AcceptsUsing corners sharedCharacters (factor 0) data98 := by decide +kernel
def certificate98 : CheckedProposal 0 12 98 := ⟨data98,rfl,rfl,sharedCharacters,corners,checked98⟩

def data99 : Proposal := ⟨12,99,333135128347195,331390472467174,334879784227215,0,0⟩
theorem checked99 : AcceptsUsing corners sharedCharacters (factor 0) data99 := by decide +kernel
def certificate99 : CheckedProposal 0 12 99 := ⟨data99,rfl,rfl,sharedCharacters,corners,checked99⟩

def data100 : Proposal := ⟨12,100,335108465191404,333440275165734,336776655217075,0,0⟩
theorem checked100 : AcceptsUsing corners sharedCharacters (factor 0) data100 := by decide +kernel
def certificate100 : CheckedProposal 0 12 100 := ⟨data100,rfl,rfl,sharedCharacters,corners,checked100⟩

def data101 : Proposal := ⟨12,101,336986385253005,335394071356947,338578699149062,0,0⟩
theorem checked101 : AcceptsUsing corners sharedCharacters (factor 0) data101 := by decide +kernel
def certificate101 : CheckedProposal 0 12 101 := ⟨data101,rfl,rfl,sharedCharacters,corners,checked101⟩

def data102 : Proposal := ⟨12,102,338769555889864,337252554378832,340286557400895,0,0⟩
theorem checked102 : AcceptsUsing corners sharedCharacters (factor 0) data102 := by decide +kernel
def certificate102 : CheckedProposal 0 12 102 := ⟨data102,rfl,rfl,sharedCharacters,corners,checked102⟩

def data103 : Proposal := ⟨12,103,340458611723193,339016385047653,341900838398733,0,0⟩
theorem checked103 : AcceptsUsing corners sharedCharacters (factor 0) data103 := by decide +kernel
def certificate103 : CheckedProposal 0 12 103 := ⟨data103,rfl,rfl,sharedCharacters,corners,checked103⟩

def data104 : Proposal := ⟨12,104,342054154440118,340686191370580,343422117509657,0,0⟩
theorem checked104 : AcceptsUsing corners sharedCharacters (factor 0) data104 := by decide +kernel
def certificate104 : CheckedProposal 0 12 104 := ⟨data104,rfl,rfl,sharedCharacters,corners,checked104⟩

def data105 : Proposal := ⟨12,105,343556752691808,342262568370737,344850937012878,0,0⟩
theorem checked105 : AcceptsUsing corners sharedCharacters (factor 0) data105 := by decide +kernel
def certificate105 : CheckedProposal 0 12 105 := ⟨data105,rfl,rfl,sharedCharacters,corners,checked105⟩

def data106 : Proposal := ⟨12,106,344966942068229,343746078003318,346187806133139,0,0⟩
theorem checked106 : AcceptsUsing corners sharedCharacters (factor 0) data106 := by decide +kernel
def certificate106 : CheckedProposal 0 12 106 := ⟨data106,rfl,rfl,sharedCharacters,corners,checked106⟩

def data107 : Proposal := ⟨12,107,346285225133373,345137249144514,347433201122232,0,0⟩
theorem checked107 : AcceptsUsing corners sharedCharacters (factor 0) data107 := by decide +kernel
def certificate107 : CheckedProposal 0 12 107 := ⟨data107,rfl,rfl,sharedCharacters,corners,checked107⟩

def data108 : Proposal := ⟨12,108,347512071507129,346436529929105,348587613085152,0,0⟩
theorem checked108 : AcceptsUsing corners sharedCharacters (factor 0) data108 := by decide +kernel
def certificate108 : CheckedProposal 0 12 108 := ⟨data108,rfl,rfl,sharedCharacters,corners,checked108⟩

def data109 : Proposal := ⟨12,109,348647917982000,347644401276789,349651434687211,0,0⟩
theorem checked109 : AcceptsUsing corners sharedCharacters (factor 0) data109 := by decide +kernel
def certificate109 : CheckedProposal 0 12 109 := ⟨data109,rfl,rfl,sharedCharacters,corners,checked109⟩

def data110 : Proposal := ⟨12,110,349693168664635,348761329439017,350625007890252,0,0⟩
theorem checked110 : AcceptsUsing corners sharedCharacters (factor 0) data110 := by decide +kernel
def certificate110 : CheckedProposal 0 12 110 := ⟨data110,rfl,rfl,sharedCharacters,corners,checked110⟩

def data111 : Proposal := ⟨12,111,350648195133589,349787711724093,351508678543084,0,0⟩
theorem checked111 : AcceptsUsing corners sharedCharacters (factor 0) data111 := by decide +kernel
def certificate111 : CheckedProposal 0 12 111 := ⟨data111,rfl,rfl,sharedCharacters,corners,checked111⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 12 ∧ j = 96
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate96
  ·
    by_cases h : k = 0 ∧ i = 12 ∧ j = 97
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate97
    ·
      by_cases h : k = 0 ∧ i = 12 ∧ j = 98
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate98
      ·
        by_cases h : k = 0 ∧ i = 12 ∧ j = 99
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate99
        ·
          by_cases h : k = 0 ∧ i = 12 ∧ j = 100
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate100
          ·
            by_cases h : k = 0 ∧ i = 12 ∧ j = 101
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate101
            ·
              by_cases h : k = 0 ∧ i = 12 ∧ j = 102
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate102
              ·
                by_cases h : k = 0 ∧ i = 12 ∧ j = 103
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate103
                ·
                  by_cases h : k = 0 ∧ i = 12 ∧ j = 104
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate104
                  ·
                    by_cases h : k = 0 ∧ i = 12 ∧ j = 105
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate105
                    ·
                      by_cases h : k = 0 ∧ i = 12 ∧ j = 106
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate106
                      ·
                        by_cases h : k = 0 ∧ i = 12 ∧ j = 107
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate107
                        ·
                          by_cases h : k = 0 ∧ i = 12 ∧ j = 108
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate108
                          ·
                            by_cases h : k = 0 ∧ i = 12 ∧ j = 109
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate109
                            ·
                              by_cases h : k = 0 ∧ i = 12 ∧ j = 110
                              · obtain ⟨rfl,rfl,rfl⟩ := h
                                exact some certificate110
                              ·
                                by_cases h : k = 0 ∧ i = 12 ∧ j = 111
                                · obtain ⟨rfl,rfl,rfl⟩ := h
                                  exact some certificate111
                                ·
                                  exact none

#print axioms checked96
#print axioms checked97
#print axioms checked98
#print axioms checked99
#print axioms checked100
#print axioms checked101
#print axioms checked102
#print axioms checked103
#print axioms checked104
#print axioms checked105
#print axioms checked106
#print axioms checked107
#print axioms checked108
#print axioms checked109
#print axioms checked110
#print axioms checked111

end ABG4.R42SlopeReplayLeaves.G256R012C06
