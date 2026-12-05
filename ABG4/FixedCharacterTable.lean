module

public import ABG4.ResiduePhaseSum

@[expose] public section

namespace ABG4.FixedCharacterTable
open ABG4.DyadicInterval ABG4.ResiduePhaseSum

/-- Product of rectangular enclosures for roots of unity on the fixed mesh. -/
structure FixedComplex (p : ℕ) where
  re : Fixed p
  im : Fixed p
deriving Repr, DecidableEq

def FixedComplex.Has {p : ℕ} (C : FixedComplex p) (z : ℂ) : Prop :=
  C.re.Has z.re ∧ C.im.Has z.im

def FixedComplex.mul {p : ℕ} (A B : FixedComplex p) : FixedComplex p :=
  ⟨(A.re.mul B.re).sub (A.im.mul B.im), (A.re.mul B.im).add (A.im.mul B.re)⟩

theorem FixedComplex.mul_sound {p : ℕ} {A B : FixedComplex p} {a b : ℂ}
    (hA : A.Has a) (hB : B.Has b) : (A.mul B).Has (a*b) := by
  exact ⟨by simpa only [FixedComplex.mul, Complex.mul_re] using
    Fixed.sub_sound (Fixed.mul_sound hA.1 hB.1) (Fixed.mul_sound hA.2 hB.2),
    by simpa only [FixedComplex.mul, Complex.mul_im] using
    Fixed.add_sound (Fixed.mul_sound hA.1 hB.2) (Fixed.mul_sound hA.2 hB.1)⟩

def FixedComplex.one (p : ℕ) : FixedComplex p := ⟨⟨denom p,denom p⟩,⟨0,0⟩⟩

theorem FixedComplex.one_sound (p : ℕ) : (FixedComplex.one p).Has 1 := by
  simp [FixedComplex.Has, FixedComplex.one, Fixed.Has]

def FixedComplex.fastPow {p : ℕ} (I : FixedComplex p) (n : ℕ) : FixedComplex p :=
  if h : n=0 then FixedComplex.one p else
  let t := I.fastPow (n/2)
  let q := t.mul t
  if n%2=0 then q else q.mul I
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem FixedComplex.fastPow_sound {p : ℕ} {I : FixedComplex p} {x : ℂ}
    (hI : I.Has x) (n : ℕ) : (I.fastPow n).Has (x^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [FixedComplex.fastPow]
    split
    · rename_i h₀
      simpa [h₀] using FixedComplex.one_sound p
    · rename_i h₀
      have hsmall := Nat.div_lt_self (Nat.pos_of_ne_zero h₀) (by decide : 1 < 2)
      have hhalf := ih (n/2) hsmall
      have H := FixedComplex.mul_sound hhalf hhalf
      dsimp only
      have hMod := Nat.mod_add_div n 2
      split
      · rename_i he
        have hn : n = n/2+n/2 := by omega
        simpa only [← pow_add, ← hn] using H
      · rename_i he
        have hn : n = n/2+n/2+1 := by omega
        simpa only [← pow_add, ← pow_succ, ← hn] using FixedComplex.mul_sound H hI

theorem character_eq_base_pow (r : Residue) : character r = (character 1)^r.val := by
  have h1 : character (1:Residue) = Complex.exp (angle 1*Complex.I) := by
    simpa only [Int.cast_one] using character_intCast 1
  rw [h1, ← Complex.exp_nat_mul, character]
  congr 1
  simp only [angle, Int.cast_natCast, Int.cast_one, one_mul, Complex.ofReal_div]
  push_cast
  ring

/-- No cell recomputes sine or cosine. It reads a power of one checked
primitive root, indexed by its exact phase residue. -/
def characterBox {p : ℕ} (A : FixedComplex p) (r : Residue) : FixedComplex p :=
  A.fastPow r.val

theorem characterBox_sound {p : ℕ} {A : FixedComplex p} (hA : A.Has (character 1))
    (r : Residue) : (characterBox A r).Has (character r) := by
  rw [character_eq_base_pow]
  exact FixedComplex.fastPow_sound hA r.val

def directBase (p : ℕ) : FixedComplex p :=
  ⟨PhaseTable.cosineAt p 1, PhaseTable.sineAt p 1⟩

theorem directBase_sound (p : ℕ) : (directBase p).Has (character 1) := by
  have h := phaseTable_character_sound p (1:Residue)
  have h1 : (1:Residue).val = 1 := by decide
  simpa only [h1, Nat.cast_one, directBase, FixedComplex.Has] using h

/-- The interval inclusion checks for a table entry are integer comparisons. -/
def FixedComplex.Covers {p : ℕ} (A B : FixedComplex p) : Prop :=
  A.re.lo ≤ B.re.lo ∧ B.re.hi ≤ A.re.hi ∧
  A.im.lo ≤ B.im.lo ∧ B.im.hi ≤ A.im.hi

instance {p : ℕ} (A B : FixedComplex p) : Decidable (FixedComplex.Covers A B) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem FixedComplex.covers_sound {p : ℕ} {A B : FixedComplex p} {x : ℂ}
    (h : A.Covers B) (hx : B.Has x) : A.Has x := by
  have hr₀ : (A.re.lo:ℝ) ≤ B.re.lo := by exact_mod_cast h.1
  have hr₁ : (B.re.hi:ℝ) ≤ A.re.hi := by exact_mod_cast h.2.1
  have hi₀ : (A.im.lo:ℝ) ≤ B.im.lo := by exact_mod_cast h.2.2.1
  have hi₁ : (B.im.hi:ℝ) ≤ A.im.hi := by exact_mod_cast h.2.2.2
  exact ⟨⟨hr₀.trans hx.1.1, hx.1.2.trans hr₁⟩,⟨hi₀.trans hx.2.1,hx.2.2.trans hi₁⟩⟩

/-- A fully materialized table can be replayed in linear time. Each check
reads the previous entry and the anchor, so any accepted prefix is reusable
as the starting point for later blocks. -/
theorem tableBlock_sound {p : ℕ} {A : FixedComplex p} (hA : A.Has (character 1))
    (T : ℕ → FixedComplex p) (first count : ℕ)
    (hfirst : (T first).Has ((character 1)^first))
    (hstep : ∀ n < count, (T (first+n+1)).Covers ((T (first+n)).mul A))
    (j : ℕ) (hj : j ≤ count) : (T (first+j)).Has ((character 1)^(first+j)) := by
  induction j with
  | zero => simpa only [add_zero] using hfirst
  | succ j ih =>
    have H := FixedComplex.covers_sound (hstep j (by omega))
      (FixedComplex.mul_sound (ih (by omega)) hA)
    rw [Nat.add_succ, pow_succ]
    exact H

theorem table_sound {p : ℕ} {A : FixedComplex p} (hA : A.Has (character 1))
    (T : ℕ → FixedComplex p) (hzero : (T 0).Has 1)
    (hstep : ∀ n < 2047, (T (n+1)).Covers ((T n).mul A)) (r : Residue) :
    (T r.val).Has (character r) := by
  rw [character_eq_base_pow]
  simpa only [zero_add] using
    tableBlock_sound hA T 0 2047 (by simpa only [pow_zero] using hzero)
      (by simpa only [zero_add] using hstep) r.val (by
        have h := ZMod.val_lt r
        omega)

end ABG4.FixedCharacterTable
