module

public import ABG4.FixedCharacterPair
public import ABG4.SparseShellMoment

@[expose] public section
namespace ABG4.FixedCharacterGrid
open ABG4.DyadicInterval ABG4.FixedCharacterPair ABG4.FixedCharacterTable
  ABG4.ModalPartialJet ABG4.Periodic ABG4.ResiduePhaseSum ABG4.ShellMomentReplay
  ABG4.SparseShellMoment

/-- Materialize all possible phase characters once and use their scalar
integer enclosures in subsequent sparse shell moments. -/
def table : Array (FixedComplex 80) :=
  Array.ofFn fun r : Fin 2048 => characterBox anchor (r.val : Residue)

theorem size_table : table.size = 2048 := Array.size_ofFn

def entry (r : Residue) : FixedComplex 80 :=
  table[r.val]'(by rw [size_table]; exact ZMod.val_lt r)

theorem entry_sound (r : Residue) : (entry r).Has (character r) := by
  change ((Array.ofFn fun k : Fin 2048 => characterBox anchor (k.val : Residue))[r.val]'
    (by rw [Array.size_ofFn]; exact ZMod.val_lt r)).Has (character r)
  rw [Array.getElem_ofFn, ZMod.natCast_zmod_val]
  exact characterBox_sound anchor_sound r

def gridMoment (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) : Fixed 80 :=
  sparseFixedMoment (fun r => (entry r).re) (fun r => (entry r).im) m uv i j

theorem gridMoment_sound (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) :
    (gridMoment m uv i j).Has (moment m uv (gridCenter i j)) :=
  sparseFixedMoment_sound (fun r => (entry r).re) (fun r => (entry r).im) m uv i j
    entry_sound

end ABG4.FixedCharacterGrid
