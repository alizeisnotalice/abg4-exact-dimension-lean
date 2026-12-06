module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G1024R161C44

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data706 : Proposal := ⟨161,706,172300499807370,171591333654986,173009665959755,0,0⟩
theorem checked706 : AcceptsUsing corners sharedCharacters (factor 2) data706 := by decide +kernel
def certificate706 : CheckedProposal 2 161 706 := ⟨data706,rfl,rfl,sharedCharacters,corners,checked706⟩

def data707 : Proposal := ⟨161,707,170980726108438,170269748765440,171691703451436,0,0⟩
theorem checked707 : AcceptsUsing corners sharedCharacters (factor 2) data707 := by decide +kernel
def certificate707 : CheckedProposal 2 161 707 := ⟨data707,rfl,rfl,sharedCharacters,corners,checked707⟩

def data708 : Proposal := ⟨161,708,169662062746467,168949336682805,170374788810129,0,0⟩
theorem checked708 : AcceptsUsing corners sharedCharacters (factor 2) data708 := by decide +kernel
def certificate708 : CheckedProposal 2 161 708 := ⟨data708,rfl,rfl,sharedCharacters,corners,checked708⟩

def data709 : Proposal := ⟨161,709,168344677803242,167630266203874,169059089402610,0,0⟩
theorem checked709 : AcceptsUsing corners sharedCharacters (factor 2) data709 := by decide +kernel
def certificate709 : CheckedProposal 2 161 709 := ⟨data709,rfl,rfl,sharedCharacters,corners,checked709⟩

def data710 : Proposal := ⟨161,710,167028739028321,166312705706448,167744772350194,0,0⟩
theorem checked710 : AcceptsUsing corners sharedCharacters (factor 2) data710 := by decide +kernel
def certificate710 : CheckedProposal 2 161 710 := ⟨data710,rfl,rfl,sharedCharacters,corners,checked710⟩

def data711 : Proposal := ⟨161,711,165714413601679,164996822908002,166432004295355,0,0⟩
theorem checked711 : AcceptsUsing corners sharedCharacters (factor 2) data711 := by decide +kernel
def certificate711 : CheckedProposal 2 161 711 := ⟨data711,rfl,rfl,sharedCharacters,corners,checked711⟩

def data712 : Proposal := ⟨161,712,164401867891465,163682784619732,165120951163198,0,0⟩
theorem checked712 : AcceptsUsing corners sharedCharacters (factor 2) data712 := by decide +kernel
def certificate712 : CheckedProposal 2 161 712 := ⟨data712,rfl,rfl,sharedCharacters,corners,checked712⟩

def data713 : Proposal := ⟨161,713,163091267207693,162370756496768,163811777918619,0,0⟩
theorem checked713 : AcceptsUsing corners sharedCharacters (factor 2) data713 := by decide +kernel
def certificate713 : CheckedProposal 2 161 713 := ⟨data713,rfl,rfl,sharedCharacters,corners,checked713⟩

def data714 : Proposal := ⟨161,714,161782775552718,161060902785495,162504648319941,0,0⟩
theorem checked714 : AcceptsUsing corners sharedCharacters (factor 2) data714 := by decide +kernel
def certificate714 : CheckedProposal 2 161 714 := ⟨data714,rfl,rfl,sharedCharacters,corners,checked714⟩

def data715 : Proposal := ⟨161,715,160476555369409,159753386068898,161199724669921,0,0⟩
theorem checked715 : AcceptsUsing corners sharedCharacters (factor 2) data715 := by decide +kernel
def certificate715 : CheckedProposal 2 161 715 := ⟨data715,rfl,rfl,sharedCharacters,corners,checked715⟩

def data716 : Proposal := ⟨161,716,159172767288005,158448367010937,159897167565073,0,0⟩
theorem checked716 : AcceptsUsing corners sharedCharacters (factor 2) data716 := by decide +kernel
def certificate716 : CheckedProposal 2 161 716 := ⟨data716,rfl,rfl,sharedCharacters,corners,checked716⟩

def data717 : Proposal := ⟨161,717,157871569872635,157146004100993,158597135644277,0,0⟩
theorem checked717 : AcceptsUsing corners sharedCharacters (factor 2) data717 := by decide +kernel
def certificate717 : CheckedProposal 2 161 717 := ⟨data717,rfl,rfl,sharedCharacters,corners,checked717⟩

def data718 : Proposal := ⟨161,718,156573119368559,155846453399417,157299785337701,0,0⟩
theorem checked718 : AcceptsUsing corners sharedCharacters (factor 2) data718 := by decide +kernel
def certificate718 : CheckedProposal 2 161 718 := ⟨data718,rfl,rfl,sharedCharacters,corners,checked718⟩

def data719 : Proposal := ⟨161,719,155277569451199,154549868285335,156005270617063,0,0⟩
theorem checked719 : AcceptsUsing corners sharedCharacters (factor 2) data719 := by decide +kernel
def certificate719 : CheckedProposal 2 161 719 := ⟨data719,rfl,rfl,sharedCharacters,corners,checked719⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 2 ∧ i = 161 ∧ j = 706
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate706
  ·
    by_cases h : k = 2 ∧ i = 161 ∧ j = 707
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate707
    ·
      by_cases h : k = 2 ∧ i = 161 ∧ j = 708
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate708
      ·
        by_cases h : k = 2 ∧ i = 161 ∧ j = 709
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate709
        ·
          by_cases h : k = 2 ∧ i = 161 ∧ j = 710
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate710
          ·
            by_cases h : k = 2 ∧ i = 161 ∧ j = 711
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate711
            ·
              by_cases h : k = 2 ∧ i = 161 ∧ j = 712
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate712
              ·
                by_cases h : k = 2 ∧ i = 161 ∧ j = 713
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate713
                ·
                  by_cases h : k = 2 ∧ i = 161 ∧ j = 714
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate714
                  ·
                    by_cases h : k = 2 ∧ i = 161 ∧ j = 715
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate715
                    ·
                      by_cases h : k = 2 ∧ i = 161 ∧ j = 716
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate716
                      ·
                        by_cases h : k = 2 ∧ i = 161 ∧ j = 717
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate717
                        ·
                          by_cases h : k = 2 ∧ i = 161 ∧ j = 718
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate718
                          ·
                            by_cases h : k = 2 ∧ i = 161 ∧ j = 719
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

end ABG4.R42SlopeReplayLeaves.G1024R161C44
