module

public import ABG4.FixedR42Inputs
public import ABG4.MaterializedPhase256
public import ABG4.IntBilinearReplay

@[expose] public section
namespace ABG4.FixedR42Center
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.IntBilinearReplay ABG4.ModalPartialJet
  ABG4.MaterializedPhase256 ABG4.Periodic ABG4.RowReplay ABG4.ShellMomentReplay
  ABG4.FixedCenterReplay ABG4.SparseShellMoment

abbrev PhaseInput := (ℤ×ℤ) → ABG4.FixedCharacterTable.FixedComplex precision

def modesAt (i j : ℕ) : PhaseInput := gridEntry i j

def momentFixed (C : PhaseInput) (m : ℕ) (uv : HorizontalOrder) : Fixed precision :=
  fixedListSum ((modeList m).map fun k =>
    integerScale (k.1^uv.1*k.2^uv.2) (fixedMask (uv.1+uv.2) (C k).re (C k).im))

theorem momentFixed_sound {C : PhaseInput} {q : Phase} {m : ℕ} (hm : m ∈ shellList)
    (hC : ∀ k ∈ modeList m, (C k).re.Has (Real.cos ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) ∧
      (C k).im.Has (Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)))
    (uv : HorizontalOrder) : (momentFixed C m uv).Has (moment m uv q) := by
  unfold momentFixed moment
  rw [← modeList_sum hm]
  apply fixedListSum_sound
  intro k hk
  simpa only [Int.cast_mul, Int.cast_pow] using
    integerScale_sound (fixedMask_sound (uv.1+uv.2) (hC k hk).1 (hC k hk).2) (k.1^uv.1*k.2^uv.2)

theorem gridMoment_sound (i j m : ℕ) (hm : m ∈ shellList) (uv : HorizontalOrder) :
    (momentFixed (modesAt i j) m uv).Has (moment m uv (center i j)) := by
  exact momentFixed_sound hm (fun k _ => gridEntry_sound i j k) uv

def zeroFixed : Fixed precision := ⟨0,0⟩

def oneFixed : Fixed precision := ⟨denom precision,denom precision⟩

def levelFixed : Fixed precision := ⟨1264536407316902116742660,1264536407316902116742661⟩

theorem zeroFixed_sound : zeroFixed.Has (0:ℝ) := by norm_num [zeroFixed, Fixed.Has]

theorem oneFixed_sound : oneFixed.Has (1:ℝ) := by norm_num [oneFixed, Fixed.Has]

theorem levelFixed_sound : levelFixed.Has (523/500 : ℝ) := by
  norm_num [levelFixed, Fixed.Has, denom]

def linearFixed (z : ℤ) (a : Index) : Fixed precision :=
  if a.u+a.v = 0 then
    match a.z with
    | 0 => (exact48 z).sub levelFixed
    | 1 => oneFixed
    | _ => zeroFixed
  else zeroFixed

theorem linearFixed_sound (z : ℤ) (a : Index) :
    (linearFixed z a).Has (linearPart a (q48 z : ℝ)) := by
  unfold linearFixed linearPart
  split_ifs
  · cases a.z
    · exact Fixed.sub_sound (exact48_sound z) levelFixed_sound
    · rename_i n
      cases n
      · exact oneFixed_sound
      · exact zeroFixed_sound
  · exact zeroFixed_sound

def heightFixed (E : ℕ → Fixed precision) (m n : ℕ) : Fixed precision :=
  fixedHeightFactor weightInput E rateInput m n

theorem heightFixed_sound {E : ℕ → Fixed precision} {z : ℝ} {m : ℕ} (hm : m ∈ shellList)
    (hE : (E m).Has (Real.exp (rate m*z))) (n : ℕ) :
    (heightFixed E m n).Has (heightFactor m n z) :=
  fixedHeightFactor_sound _ _ _ _ _ (weight_sound hm) hE (rate_sound hm)

def Suggested (z : ℤ) (a : Index) (M F : ℕ → Fixed precision) (J : Fixed precision) : Prop :=
  SumCovers shellList (linearFixed z a) J F M

instance (z : ℤ) (a : Index) (M F : ℕ → Fixed precision) (J : Fixed precision) :
    Decidable (Suggested z a M F J) := inferInstanceAs (Decidable (SumCovers _ _ _ _ _))

theorem suggested_sound {z : ℤ} {q : Phase} {a : Index} {M F : ℕ → Fixed precision}
    {J : Fixed precision} (hJ : Suggested z a M F J)
    (hM : ∀ m ∈ shellList, (M m).Has (moment m (a.u,a.v) q))
    (hF : ∀ m ∈ shellList, (F m).Has (heightFactor m a.z (q48 z : ℝ))) :
    J.Has (raw a q (q48 z : ℝ)) := by
  rw [raw_eq_moment_factorization, ← shellList_sum]
  exact sumCovers_sound shellList hF hM (linearFixed_sound z a) hJ

def centerFixed (d : Proposal) (E : ℕ → Fixed precision) (a : Index) : Fixed precision :=
  IntBilinearReplay.round (linearProductSum shellList (linearFixed d.z a)
    (fun m => heightFixed E m a.z) (fun m => momentFixed (modesAt d.i d.j) m (a.u,a.v)))

theorem centerFixed_sound (d : Proposal) (E : ℕ → Fixed precision)
    (hE : ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.z : ℝ)))) (a : Index) :
    (centerFixed d E a).Has (raw a (center d.i d.j) (q48 d.z : ℝ)) :=
  suggested_sound (round_covers shellList _ _ _)
    (fun m hm => gridMoment_sound d.i d.j m hm (a.u,a.v))
    (fun m hm => heightFixed_sound hm (hE m hm) a.z)

end ABG4.FixedR42Center
