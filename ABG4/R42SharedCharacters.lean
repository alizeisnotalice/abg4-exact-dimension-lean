module

public import ABG4.R42AdaptiveSlopeReplay
public import ABG4.MaterializedPhase256

@[expose] public section
namespace ABG4.R42SharedCharacters

open ABG4.FixedCharacterPair ABG4.FixedCharacterTable ABG4.ResiduePhaseSum
  ABG4.MaterializedPhase256 ABG4.R42AdaptiveSlopeReplay

/-- Reuse the already kernel-checked table of 512 fourth powers. Every
residue needs at most the addition of one of four primitive residues. -/
def sharedEntry (r : Residue) : FixedComplex 80 :=
  let t := literalTable (r.val/4)
  if r.val%4 = 0 then t else t.mul (anchor.fastPow (r.val%4))

theorem sharedEntry_sound (r : Residue) : (sharedEntry r).Has (character r) := by
  rw [character_eq_base_pow]
  have hv := ZMod.val_lt r
  have ht := literalTable_sound (r.val/4) (by omega)
  have he : 4*(r.val/4)+r.val%4 = r.val := by omega
  unfold sharedEntry
  split
  · rename_i h
    have he' : 4*(r.val/4) = r.val := by omega
    simpa only [he'] using ht
  · have hh := FixedComplex.mul_sound ht (FixedComplex.fastPow_sound anchor_sound (r.val%4))
    rwa [← pow_add,he] at hh

def sharedCharacters : CharacterModel where
  entry := sharedEntry
  sound := sharedEntry_sound

#print axioms sharedEntry_sound

end ABG4.R42SharedCharacters
