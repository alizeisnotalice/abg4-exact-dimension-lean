module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R155C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data706 : Proposal := ⟨155,706,172313336099091,171588397277698,173038274920483,0,0⟩
theorem checked706 : AcceptsUsing corners sharedCharacters (factor 2) data706 := by decide +kernel
def certificate706 : CheckedProposal 2 155 706 := ⟨data706,rfl,rfl,sharedCharacters,corners,checked706⟩

def data707 : Proposal := ⟨155,707,170967806235700,170245380540998,171690231930402,0,0⟩
theorem checked707 : AcceptsUsing corners sharedCharacters (factor 2) data707 := by decide +kernel
def certificate707 : CheckedProposal 2 155 707 := ⟨data707,rfl,rfl,sharedCharacters,corners,checked707⟩

def data708 : Proposal := ⟨155,708,169623056488187,168903268458319,170342844518056,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 155 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨155,709,168279263434595,167562237086940,168996289782251,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 155 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨155,710,166936603779224,166222462438925,167650745119522,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 155 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨155,711,165595254105210,164884120230416,166306387980005,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 155 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨155,712,164255390620184,163547385624547,164963395615821,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 155 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨155,713,162917188895783,162210086995953,163624290795614,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 155 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨155,714,161580823601893,160872358119861,162289289083924,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 155 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨155,715,160246468236540,159536705231934,160956231241145,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 155 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨155,716,158914294852447,158203300496797,159625289208098,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 155 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨155,717,157584473781293,156872314245711,158296633316876,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 155 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨155,718,156257173356796,155543914697407,156970432016185,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 155 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨155,719,154932559637774,154218267679350,155646851596197,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 155 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 155 ∧ j = 706
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate706
  ·
    by_cases h : k = 2 ∧ i = 155 ∧ j = 707
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate707
    ·
      by_cases h : k = 2 ∧ i = 155 ∧ j = 708
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate708
      ·
        by_cases h : k = 2 ∧ i = 155 ∧ j = 709
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate709
        ·
          by_cases h : k = 2 ∧ i = 155 ∧ j = 710
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate710
          ·
            by_cases h : k = 2 ∧ i = 155 ∧ j = 711
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate711
            ·
              by_cases h : k = 2 ∧ i = 155 ∧ j = 712
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate712
              ·
                by_cases h : k = 2 ∧ i = 155 ∧ j = 713
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate713
                ·
                  by_cases h : k = 2 ∧ i = 155 ∧ j = 714
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate714
                  ·
                    by_cases h : k = 2 ∧ i = 155 ∧ j = 715
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate715
                    ·
                      by_cases h : k = 2 ∧ i = 155 ∧ j = 716
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate716
                      ·
                        by_cases h : k = 2 ∧ i = 155 ∧ j = 717
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate717
                        ·
                          by_cases h : k = 2 ∧ i = 155 ∧ j = 718
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate718
                          ·
                            by_cases h : k = 2 ∧ i = 155 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R155C44
