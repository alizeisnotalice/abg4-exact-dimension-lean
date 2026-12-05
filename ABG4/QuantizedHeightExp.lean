module

public import ABG4.FixedCenterReplay

@[expose] public section

namespace ABG4.QuantizedHeightExp
open Finset
open ABG4.RealInterval ABG4.DyadicInterval ABG4.ModalPartialJet ABG4.Periodic

def shortError : ℚ := 2*(1/128)^8/(8:ℕ).factorial

/-- This polynomial is used only for sub-bin increments. Its tighter radius
keeps the certified remainder below the dyadic rounding unit at 64 bits. -/
theorem short_remainder {x : ℝ} (hx : |x| ≤ 1/128) :
    |Real.exp x - ∑ j ∈ range 8, (expCoeff j : ℝ)*x^j| ≤ (shortError : ℝ) := by
  have hb : ‖(x : ℂ)‖ / (9:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by norm_num)]
    linarith
  have he := Complex.exp_bound' (n := 8) hb
  have hc :
      |Real.exp x - ∑ j ∈ range 8, (expCoeff j : ℝ)*x^j| ≤ |x|^8/(8:ℕ).factorial*2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, ← Complex.ofReal_sub, expCoeff, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, one_div_mul_eq_div] using he
  apply hc.trans
  simp only [shortError, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, div_mul_eq_mul_div]
  rw [mul_comm (|x|^8) 2]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 8) (by norm_num))
    (by positivity)

def shortExp {p : ℕ} (I : Fixed p) : Fixed p :=
  widen (fixedPoly p I expCoeff 8) shortError

theorem shortExp_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hi : I.Has x) (hx : |x| ≤ 1/128) :
    (shortExp I).Has (Real.exp x) :=
  widen_sound (fixedPoly_sound hi expCoeff 8) (short_remainder hx)

/-- Binary exponentiation stays on the integer mesh and uses logarithmically
many outward-rounded products, even at a large height-table index. -/
def fastPow {p : ℕ} (I : Fixed p) (n : ℕ) : Fixed p :=
  if h : n = 0 then ⟨denom p,denom p⟩ else
  let t := fastPow I (n/2)
  let q := t.mul t
  if n%2 = 0 then q else q.mul I
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem fastPow_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) (n : ℕ) :
    (fastPow I n).Has (x^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [fastPow]
    split
    · rename_i h₀
      simp [h₀, Fixed.Has]
    · rename_i h₀
      have hsmall := Nat.div_lt_self (Nat.pos_of_ne_zero h₀) (by decide : 1 < 2)
      have hhalf := ih (n/2) hsmall
      have H := Fixed.mul_sound hhalf hhalf
      dsimp only
      have hMod := Nat.mod_add_div n 2
      split
      · rename_i he
        have hn : n = n/2+n/2 := by omega
        simpa only [← pow_add, ← hn] using H
      · rename_i he
        have hn : n = n/2+n/2+1 := by omega
        have K := Fixed.mul_sound H hx
        simpa only [← pow_add, ← pow_succ, ← hn] using K

def heightBin (z : ℚ) : ℕ := (⌊z*1024⌋ : ℤ).toNat

theorem heightBin_bounds {z : ℚ} (hz : 0 ≤ z) :
    (heightBin z : ℚ)/1024 ≤ z ∧ z-(heightBin z : ℚ)/1024 < 1/1024 := by
  have hpos : (0 : ℤ) ≤ ⌊z*1024⌋ := Int.le_floor.mpr (mul_nonneg hz (by norm_num : (0:ℚ) ≤ 1024))
  have hi : (heightBin z : ℚ) = (⌊z*1024⌋ : ℤ) := by
    unfold heightBin
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hi]
  constructor
  · apply (div_le_iff₀ (by norm_num)).mpr
    exact Int.floor_le _
  · have H := Int.lt_floor_add_one (z*1024)
    linarith only [H]

theorem rate_abs_le_eight (m : ℕ) (hm : m ≤ 64) : |rate m| ≤ 8 := by
  rw [rate, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : (m:ℝ) ≤ 64 := by exact_mod_cast hm
  have hS := Real.sqrt_le_sqrt h
  norm_num at hS
  exact hS

def unitDecay {p : ℕ} (R : Fixed p) : Fixed p :=
  shortExp (R.mul (fixedPoint p (1/1024)))

theorem unitDecay_sound {p : ℕ} {R : Fixed p} {r : ℝ} (hR : R.Has r) (hr : |r| ≤ 8) :
    (unitDecay R).Has (Real.exp (r/1024)) := by
  have H := Fixed.mul_sound hR (fixedPoint_sound p (1/1024))
  have hx : |r*(↑(1/1024:ℚ):ℝ)| ≤ 1/128 := by
    rw [abs_mul]
    norm_num
    linarith
  simpa only [unitDecay, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ← div_eq_mul_one_div] using
    shortExp_sound H hx

/-- A checked shell base yields a reusable enclosure on the 1/1024 height grid. -/
def binDecay {p : ℕ} (R : Fixed p) (k : ℕ) : Fixed p := fastPow (unitDecay R) k

theorem binDecay_sound {p : ℕ} {R : Fixed p} {r : ℝ} (hR : R.Has r) (hr : |r| ≤ 8) (k : ℕ) :
    (binDecay R k).Has (Real.exp (r*((k:ℝ)/1024))) := by
  have H := fastPow_sound (unitDecay_sound hR hr) k
  have h : (k:ℝ)*(r/1024) = r*((k:ℝ)/1024) := by ring
  rw [← h, Real.exp_nat_mul]
  exact H

/-- A cached grid-height exponential needs only one small polynomial
evaluation to move to the proposed center height. -/
def fromBin {p : ℕ} (R A : Fixed p) (z : ℚ) (k : ℕ) : Fixed p :=
  let residual := z-(k:ℚ)/1024
  A.mul (shortExp (R.mul (fixedPoint p residual)))

theorem fromBin_sound {p : ℕ} {R A : Fixed p} {r : ℝ} (hR : R.Has r) (hr : |r| ≤ 8)
    {z : ℚ} {k : ℕ} (hA : A.Has (Real.exp (r*((k:ℝ)/1024))))
    (hz₀ : (k:ℚ)/1024 ≤ z) (hz₁ : z-(k:ℚ)/1024 ≤ 1/1024) :
    (fromBin R A z k).Has (Real.exp (r*z)) := by
  let δ := z-(k:ℚ)/1024
  have hδ : (0:ℝ) ≤ (δ:ℝ) := by exact_mod_cast sub_nonneg.mpr hz₀
  have hd : (δ:ℝ) ≤ 1/1024 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (show δ ≤ 1/1024 from hz₁)
  have hsmall : |r*(δ:ℝ)| ≤ 1/128 := by
    rw [abs_mul, abs_of_nonneg hδ]
    have hh := mul_le_mul hr hd hδ (by norm_num : (0:ℝ) ≤ 8)
    linarith
  have H := Fixed.mul_sound hA (shortExp_sound (Fixed.mul_sound hR (fixedPoint_sound p δ)) hsmall)
  have he : r*(z:ℝ) = r*((k:ℝ)/1024)+r*(δ:ℝ) := by push_cast [δ]; ring
  rw [he, Real.exp_add]
  exact H

/-- Self-contained evaluation when the height-grid table has not been loaded. -/
def quantizedExp {p : ℕ} (R : Fixed p) (z : ℚ) : Fixed p :=
  let k := heightBin z
  fromBin R (binDecay R k) z k

theorem quantizedExp_sound {p : ℕ} {R : Fixed p} {r : ℝ} (hR : R.Has r) (hr : |r| ≤ 8)
    {z : ℚ} (hz : 0 ≤ z) : (quantizedExp R z).Has (Real.exp (r*z)) :=
  fromBin_sound hR hr (binDecay_sound hR hr (heightBin z))
    (heightBin_bounds hz).1 (heightBin_bounds hz).2.le

end ABG4.QuantizedHeightExp
