module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R159C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data706 : Proposal := ⟨159,706,172270539973565,171565729813725,172975350133406,0,0⟩
theorem checked706 : AcceptsUsing corners sharedCharacters (factor 2) data706 := by decide +kernel
def certificate706 : CheckedProposal 2 159 706 := ⟨data706,rfl,rfl,sharedCharacters,corners,checked706⟩

def data707 : Proposal := ⟨159,707,170941959889262,170235337416189,171648582362336,0,0⟩
theorem checked707 : AcceptsUsing corners sharedCharacters (factor 2) data707 := by decide +kernel
def certificate707 : CheckedProposal 2 159 707 := ⟨data707,rfl,rfl,sharedCharacters,corners,checked707⟩

def data708 : Proposal := ⟨159,708,169614385720225,168906013439231,170322758001219,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 159 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨159,709,168287988577951,167577929739238,168998047416663,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 159 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨159,710,166962939388243,166251257899977,167674620876510,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 159 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨159,711,165639408649808,164926168987045,166352648312570,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 159 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨159,712,164317566187287,163602833296991,165032299077583,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 159 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨159,713,162997580899556,162281420101952,163713741697161,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 159 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨159,714,161679620504139,160962097390724,162397143617553,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 159 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨159,715,160363851278668,159645031607193,161082670950143,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 159 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨159,716,159050437800382,158330387387162,159770488213603,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 159 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨159,717,157739542684673,157018327294623,158460758074723,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 159 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨159,718,156431326323762,155709011558571,157153641088953,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 159 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨159,719,155125946626608,154402597811491,155849295441725,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 159 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 159 ∧ j = 706
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate706
  ·
    by_cases h : k = 2 ∧ i = 159 ∧ j = 707
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate707
    ·
      by_cases h : k = 2 ∧ i = 159 ∧ j = 708
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate708
      ·
        by_cases h : k = 2 ∧ i = 159 ∧ j = 709
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate709
        ·
          by_cases h : k = 2 ∧ i = 159 ∧ j = 710
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate710
          ·
            by_cases h : k = 2 ∧ i = 159 ∧ j = 711
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate711
            ·
              by_cases h : k = 2 ∧ i = 159 ∧ j = 712
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate712
              ·
                by_cases h : k = 2 ∧ i = 159 ∧ j = 713
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate713
                ·
                  by_cases h : k = 2 ∧ i = 159 ∧ j = 714
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate714
                  ·
                    by_cases h : k = 2 ∧ i = 159 ∧ j = 715
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate715
                    ·
                      by_cases h : k = 2 ∧ i = 159 ∧ j = 716
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate716
                      ·
                        by_cases h : k = 2 ∧ i = 159 ∧ j = 717
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate717
                        ·
                          by_cases h : k = 2 ∧ i = 159 ∧ j = 718
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate718
                          ·
                            by_cases h : k = 2 ∧ i = 159 ∧ j = 719
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate719
                            ·
                              exact none

#print axioms checked706
#print axioms checked707
#print axioms checked708
#print axioms checked709
#print axioms checked710
#print axioms checked711
#print axioms checked712
#print axioms checked713
#print axioms checked714
#print axioms checked715
#print axioms checked716
#print axioms checked717
#print axioms checked718
#print axioms checked719

end ABG4.R42SlopeReplayLeaves.G1024R159C44
