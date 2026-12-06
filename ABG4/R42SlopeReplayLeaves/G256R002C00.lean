module

public import ABG4.R42SlopeLedger
public import ABG4.R42SharedCharacters
public import ABG4.R42SlopeCorners

@[expose] public section
namespace ABG4.R42SlopeReplayLeaves.G256R002C00

open ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42SlopeLedger ABG4.R42CatalogAssembly
open ABG4.R42SharedCharacters
open ABG4.R42SlopeCorners
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def data2 : Proposal := ⟨2,2,3669074358160,3502461257409,3835687458910,0,0⟩
theorem checked2 : AcceptsUsing corners sharedCharacters (factor 0) data2 := by decide +kernel
def certificate2 : CheckedProposal 0 2 2 := ⟨data2,rfl,rfl,sharedCharacters,corners,checked2⟩

def data3 : Proposal := ⟨2,3,3790187340043,3609664918730,3970709761356,0,0⟩
theorem checked3 : AcceptsUsing corners sharedCharacters (factor 0) data3 := by decide +kernel
def certificate3 : CheckedProposal 0 2 3 := ⟨data3,rfl,rfl,sharedCharacters,corners,checked3⟩

def data4 : Proposal := ⟨2,4,3930828874478,3740675861676,4120981887280,0,0⟩
theorem checked4 : AcceptsUsing corners sharedCharacters (factor 0) data4 := by decide +kernel
def certificate4 : CheckedProposal 0 2 4 := ⟨data4,rfl,rfl,sharedCharacters,corners,checked4⟩

def data5 : Proposal := ⟨2,5,4085912062296,3890751811907,4281072312685,0,0⟩
theorem checked5 : AcceptsUsing corners sharedCharacters (factor 0) data5 := by decide +kernel
def certificate5 : CheckedProposal 0 2 5 := ⟨data5,rfl,rfl,sharedCharacters,corners,checked5⟩

def data6 : Proposal := ⟨2,6,4249871651804,4053198588096,4446544715512,0,0⟩
theorem checked6 : AcceptsUsing corners sharedCharacters (factor 0) data6 := by decide +kernel
def certificate6 : CheckedProposal 0 2 6 := ⟨data6,rfl,rfl,sharedCharacters,corners,checked6⟩

def data7 : Proposal := ⟨2,7,4416858310569,4222757904031,4610958717107,0,0⟩
theorem checked7 : AcceptsUsing corners sharedCharacters (factor 0) data7 := by decide +kernel
def certificate7 : CheckedProposal 0 2 7 := ⟨data7,rfl,rfl,sharedCharacters,corners,checked7⟩

def data8 : Proposal := ⟨2,8,4580927317074,4393174533620,4768680100527,0,0⟩
theorem checked8 : AcceptsUsing corners sharedCharacters (factor 0) data8 := by decide +kernel
def certificate8 : CheckedProposal 0 2 8 := ⟨data8,rfl,rfl,sharedCharacters,corners,checked8⟩

def data9 : Proposal := ⟨2,9,4736215106790,4558715757593,4913714455988,0,0⟩
theorem checked9 : AcceptsUsing corners sharedCharacters (factor 0) data9 := by decide +kernel
def certificate9 : CheckedProposal 0 2 9 := ⟨data9,rfl,rfl,sharedCharacters,corners,checked9⟩

def data10 : Proposal := ⟨2,10,4877099873852,4713951854456,5040247893248,0,0⟩
theorem checked10 : AcceptsUsing corners sharedCharacters (factor 0) data10 := by decide +kernel
def certificate10 : CheckedProposal 0 2 10 := ⟨data10,rfl,rfl,sharedCharacters,corners,checked10⟩

def data11 : Proposal := ⟨2,11,4998345060566,4853472545062,5143217576069,0,0⟩
theorem checked11 : AcceptsUsing corners sharedCharacters (factor 0) data11 := by decide +kernel
def certificate11 : CheckedProposal 0 2 11 := ⟨data11,rfl,rfl,sharedCharacters,corners,checked11⟩

def data12 : Proposal := ⟨2,12,5095226840072,4972250171214,5218203508930,0,0⟩
theorem checked12 : AcceptsUsing corners sharedCharacters (factor 0) data12 := by decide +kernel
def certificate12 : CheckedProposal 0 2 12 := ⟨data12,rfl,rfl,sharedCharacters,corners,checked12⟩

def data13 : Proposal := ⟨2,13,5163648518091,5065658896774,5261638139408,0,0⟩
theorem checked13 : AcceptsUsing corners sharedCharacters (factor 0) data13 := by decide +kernel
def certificate13 : CheckedProposal 0 2 13 := ⟨data13,rfl,rfl,sharedCharacters,corners,checked13⟩

def data14 : Proposal := ⟨2,14,5200246157117,5129725015439,5270767298795,0,0⟩
theorem checked14 : AcceptsUsing corners sharedCharacters (factor 0) data14 := by decide +kernel
def certificate14 : CheckedProposal 0 2 14 := ⟨data14,rfl,rfl,sharedCharacters,corners,checked14⟩

def data15 : Proposal := ⟨2,15,5202490738710,5135294139537,5269687337884,0,0⟩
theorem checked15 : AcceptsUsing corners sharedCharacters (factor 0) data15 := by decide +kernel
def certificate15 : CheckedProposal 0 2 15 := ⟨data15,rfl,rfl,sharedCharacters,corners,checked15⟩

def ledger (k : Fin 3) (i j : ℕ) : Option (CheckedProposal k i j) := by
  by_cases h : k = 0 ∧ i = 2 ∧ j = 2
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact some certificate2
  ·
    by_cases h : k = 0 ∧ i = 2 ∧ j = 3
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact some certificate3
    ·
      by_cases h : k = 0 ∧ i = 2 ∧ j = 4
      · obtain ⟨rfl,rfl,rfl⟩ := h
        exact some certificate4
      ·
        by_cases h : k = 0 ∧ i = 2 ∧ j = 5
        · obtain ⟨rfl,rfl,rfl⟩ := h
          exact some certificate5
        ·
          by_cases h : k = 0 ∧ i = 2 ∧ j = 6
          · obtain ⟨rfl,rfl,rfl⟩ := h
            exact some certificate6
          ·
            by_cases h : k = 0 ∧ i = 2 ∧ j = 7
            · obtain ⟨rfl,rfl,rfl⟩ := h
              exact some certificate7
            ·
              by_cases h : k = 0 ∧ i = 2 ∧ j = 8
              · obtain ⟨rfl,rfl,rfl⟩ := h
                exact some certificate8
              ·
                by_cases h : k = 0 ∧ i = 2 ∧ j = 9
                · obtain ⟨rfl,rfl,rfl⟩ := h
                  exact some certificate9
                ·
                  by_cases h : k = 0 ∧ i = 2 ∧ j = 10
                  · obtain ⟨rfl,rfl,rfl⟩ := h
                    exact some certificate10
                  ·
                    by_cases h : k = 0 ∧ i = 2 ∧ j = 11
                    · obtain ⟨rfl,rfl,rfl⟩ := h
                      exact some certificate11
                    ·
                      by_cases h : k = 0 ∧ i = 2 ∧ j = 12
                      · obtain ⟨rfl,rfl,rfl⟩ := h
                        exact some certificate12
                      ·
                        by_cases h : k = 0 ∧ i = 2 ∧ j = 13
                        · obtain ⟨rfl,rfl,rfl⟩ := h
                          exact some certificate13
                        ·
                          by_cases h : k = 0 ∧ i = 2 ∧ j = 14
                          · obtain ⟨rfl,rfl,rfl⟩ := h
                            exact some certificate14
                          ·
                            by_cases h : k = 0 ∧ i = 2 ∧ j = 15
                            · obtain ⟨rfl,rfl,rfl⟩ := h
                              exact some certificate15
                            ·
                              exact none

#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms checked6
#print axioms checked7
#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15

end ABG4.R42SlopeReplayLeaves.G256R002C00
