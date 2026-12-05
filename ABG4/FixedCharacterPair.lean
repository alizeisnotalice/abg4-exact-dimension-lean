module

public import ABG4.FixedCharacterTable
public import ABG4.RowReplayPairData

@[expose] public section

namespace ABG4.FixedCharacterPair
open ABG4.FixedCharacterTable ABG4.ResiduePhaseSum ABG4.DyadicInterval
  ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval

/-- The single shared anchor. These integer endpoints are replayed against
the certified trigonometric primitive exactly once. -/
def anchor : FixedComplex 80 :=
  ⟨⟨1208920130179513785331760,1208920130179513785331763⟩,
    ⟨3708932144210887464771,3708932144210887464787⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem anchor_replayed : anchor = directBase 80 := by decide +kernel

theorem anchor_sound : anchor.Has (character 1) := anchor_replayed.symm ▸ directBase_sound 80

def poweredCos (n : ℤ) : Box := (characterBox anchor (n:Residue)).re.toBox
def poweredSin (n : ℤ) : Box := (characterBox anchor (n:Residue)).im.toBox

theorem poweredCos_sound (n : ℤ) : (poweredCos n).Has (Real.cos (angle n)) := by
  apply Fixed.toBox_sound
  have H := (characterBox_sound anchor_sound (n:Residue)).1
  simpa only [character_intCast, Complex.exp_ofReal_mul_I_re] using H

theorem poweredSin_sound (n : ℤ) : (poweredSin n).Has (Real.sin (angle n)) := by
  apply Fixed.toBox_sound
  have H := (characterBox_sound anchor_sound (n:Residue)).2
  simpa only [character_intCast, Complex.exp_ofReal_mul_I_im] using H

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem powered_cos_checks : ∀ t ∈ cosData, covers t.2 (poweredCos t.1) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem powered_sin_checks : ∀ t ∈ sinData, covers t.2 (poweredSin t.1) := by
  decide +kernel

end ABG4.FixedCharacterPair
