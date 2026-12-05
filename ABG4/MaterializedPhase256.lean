module

public import ABG4.MaterializedPhase256Data
public import ABG4.FixedCharacterPair
public import ABG4.PeriodicTensorPeano4

@[expose] public section

namespace ABG4.MaterializedPhase256

open ABG4.DyadicInterval ABG4.FixedCharacterPair ABG4.FixedCharacterTable
  ABG4.Periodic ABG4.ResiduePhaseSum

private def base : FixedComplex 80 :=
  let square := anchor.mul anchor
  square.mul square

private theorem base_sound : base.Has ((character 1)^4) := by
  have h := FixedComplex.mul_sound anchor_sound anchor_sound
  simpa only [base, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two] using
    FixedComplex.mul_sound h h

private def replayValue (n : ℕ) : FixedComplex 80 :=
  if n = 0 then FixedComplex.one 80 else
  if n = 1 then base else
  let half := literalTable (n/2)
  let square := half.mul half
  if n % 2 = 0 then square else square.mul base

private def checkBlock (first : ℕ) : Bool :=
  (List.range 32).all fun j => decide (literalTable (first+j) = replayValue (first+j))

private abbrev Check (first : ℕ) : Prop := checkBlock first = true

section Replay
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem check00 : Check 0 := by decide +kernel
private theorem check01 : Check 32 := by decide +kernel
private theorem check02 : Check 64 := by decide +kernel
private theorem check03 : Check 96 := by decide +kernel
private theorem check04 : Check 128 := by decide +kernel
private theorem check05 : Check 160 := by decide +kernel
private theorem check06 : Check 192 := by decide +kernel
private theorem check07 : Check 224 := by decide +kernel
private theorem check08 : Check 256 := by decide +kernel
private theorem check09 : Check 288 := by decide +kernel
private theorem check10 : Check 320 := by decide +kernel
private theorem check11 : Check 352 := by decide +kernel
private theorem check12 : Check 384 := by decide +kernel
private theorem check13 : Check 416 := by decide +kernel
private theorem check14 : Check 448 := by decide +kernel
private theorem check15 : Check 480 := by decide +kernel

end Replay

private theorem check_chunk (b : ℕ) (hb : b < 16) : Check (32*b) := by
  interval_cases b
  · exact check00
  · exact check01
  · exact check02
  · exact check03
  · exact check04
  · exact check05
  · exact check06
  · exact check07
  · exact check08
  · exact check09
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

private theorem literalTable_checked (n : ℕ) (hn : n < 512) :
    literalTable n = replayValue n := by
  have hb : n/32 < 16 := by omega
  have hc : n%32 < 32 := Nat.mod_lt _ (by decide)
  have e : 32*(n/32)+n%32 = n := by omega
  have h := of_decide_eq_true (List.all_eq_true.mp (check_chunk (n/32) hb) _ (List.mem_range.mpr hc))
  simpa only [e] using h

private theorem literalTable_power_sound (n : ℕ) (hn : n < 512) :
    (literalTable n).Has (((character 1)^4)^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [literalTable_checked n hn]
    unfold replayValue
    split_ifs with hzero hone heven
    · subst n
      simpa only [pow_zero] using FixedComplex.one_sound 80
    · subst n
      simpa only [pow_one] using base_sound
    · have hh := ih (n/2) (by omega) (by omega)
      have h := FixedComplex.mul_sound hh hh
      have en : n = n/2+n/2 := by omega
      simpa only [← pow_add, ← en] using h
    · have hh := ih (n/2) (by omega) (by omega)
      have h := FixedComplex.mul_sound (FixedComplex.mul_sound hh hh) base_sound
      have en : n = n/2+n/2+1 := by omega
      have h' : (let half := literalTable (n/2); (half.mul half).mul base).Has
          (((character 1)^4)^(n/2+n/2+1)) := by
        rw [pow_succ, pow_add]
        exact h
      rwa [← en] at h'

/-- Every literal entry encloses the exact character at four times its index. -/
theorem literalTable_sound (n : ℕ) (hn : n < 512) :
    (literalTable n).Has ((character 1)^(4*n)) := by
  rw [pow_mul]
  exact literalTable_power_sound n hn

/-- Reduce signed phase indices before the fixed-depth table lookup. -/
def entry (n : ℤ) : FixedComplex 80 := literalTable (n % 512).toNat

private theorem residue_reduce (n : ℤ) :
    (↑(4*n) : Residue) = ↑(4*(n%512)) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2048).mpr
  exact ⟨-(n/512), by have h := Int.mul_ediv_add_emod n 512; omega⟩

theorem entry_sound (n : ℤ) : (entry n).Has (character (↑(4*n) : Residue)) := by
  let q := (n%512).toNat
  have hqint : (q : ℤ) = n%512 := Int.toNat_of_nonneg (Int.emod_nonneg n (by decide))
  have hq : q < 512 := by omega
  have hcast : (↑(4*(n%512)) : Residue) = ↑(4*q : ℕ) := by
    rw [← hqint]
    push_cast
    norm_num
  rw [residue_reduce, hcast, character_eq_base_pow, ZMod.val_natCast_of_lt (by omega : 4*q < 2048)]
  exact literalTable_sound q hq

/-- The first argument is the y index and the second is the x index. -/
noncomputable def center (i j : ℕ) : Phase :=
  ((2*(j:ℝ)+1)*Real.pi/256, (2*(i:ℝ)+1)*Real.pi/256)

theorem center_eq_middle (i j : ℕ) :
    center i j = (PeriodicTensorPeano4.middle (Real.pi/256) j,
      PeriodicTensorPeano4.middle (Real.pi/256) i) := by
  simp only [center, PeriodicTensorPeano4.middle, PeriodicTensorPeano4.cut]
  congr 1 <;> ring

theorem gridAngle_eq (i j : ℕ) (k : ℤ × ℤ) :
    angle (4 * PhaseTable.rawIndex i j k) =
      (k.1 : ℝ)*(center i j).1 + (k.2 : ℝ)*(center i j).2 := by
  simp only [angle, PhaseTable.rawIndex, center, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring

def gridEntry (i j : ℕ) (k : ℤ × ℤ) : FixedComplex 80 :=
  entry (PhaseTable.rawIndex i j k)

theorem gridEntry_sound (i j : ℕ) (k : ℤ × ℤ) :
    let arg := (k.1 : ℝ)*(center i j).1 + (k.2 : ℝ)*(center i j).2
    (gridEntry i j k).re.Has (Real.cos arg) ∧ (gridEntry i j k).im.Has (Real.sin arg) := by
  have h := entry_sound (PhaseTable.rawIndex i j k)
  simpa only [FixedComplex.Has, gridEntry, character_intCast, gridAngle_eq,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h

end ABG4.MaterializedPhase256
