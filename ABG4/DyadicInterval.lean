module

public import ABG4.RealInterval

@[expose] public section

namespace ABG4.DyadicInterval
open ABG4.RealInterval Finset

/-- Reduced rational normalization is absent from the inner arithmetic loop.
A value in Fixed p represents two integers divided by the shared 2^p. -/
structure Fixed (p : ℕ) where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

def denom (p : ℕ) : ℤ := 2^p

theorem denom_pos (p : ℕ) : 0 < denom p := by unfold denom; positivity

theorem denom_real_pos (p : ℕ) : 0 < (denom p : ℝ) := by exact_mod_cast denom_pos p

def Fixed.Has {p : ℕ} (I : Fixed p) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x*(denom p : ℝ) ∧ x*(denom p : ℝ) ≤ (I.hi : ℝ)

def Fixed.raw {p : ℕ} (I : Fixed p) : Box := ⟨I.lo,I.hi⟩

def fromBox (p : ℕ) (B : Box) : Fixed p :=
  ⟨⌊B.lo * scale p⌋, ⌈B.hi * scale p⌉⟩

theorem fromBox_sound (p : ℕ) {B : Box} {x : ℝ} (h : B.Has x) :
    (fromBox p B).Has x := by
  have hr : (scale p : ℝ) = (denom p : ℝ) := by simp [scale, denom]
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr (Int.floor_le (B.lo*scale p))
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr (Int.le_ceil (B.hi*scale p))
  push_cast at h₁ h₂
  rw [hr] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right h.1 (denom_real_pos p).le),
    (mul_le_mul_of_nonneg_right h.2 (denom_real_pos p).le).trans h₂⟩

def Fixed.toBox {p : ℕ} (I : Fixed p) : Box :=
  ⟨I.lo / scale p, I.hi / scale p⟩

theorem Fixed.toBox_sound {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) :
    I.toBox.Has x := by
  have hp := denom_real_pos p
  have hr : (scale p : ℝ) = (denom p : ℝ) := by simp [scale, denom]
  simp only [Fixed.toBox, Box.Has, Rat.cast_div, Rat.cast_intCast, hr]
  exact ⟨(div_le_iff₀ hp).mpr h.1, (le_div_iff₀ hp).mpr h.2⟩

def Fixed.add {p : ℕ} (I J : Fixed p) : Fixed p := ⟨I.lo+J.lo,I.hi+J.hi⟩

def Fixed.neg {p : ℕ} (I : Fixed p) : Fixed p := ⟨-I.hi,-I.lo⟩

def Fixed.sub {p : ℕ} (I J : Fixed p) : Fixed p := I.add J.neg

theorem Fixed.add_sound {p : ℕ} {I J : Fixed p} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.add J).Has (x+y) := by
  simpa only [Fixed.Has, Fixed.add, Int.cast_add, add_mul] using
    ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Fixed.neg_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) :
    I.neg.Has (-x) := by
  simpa only [Fixed.Has, Fixed.neg, Int.cast_neg, neg_mul] using
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem Fixed.sub_sound {p : ℕ} {I J : Fixed p} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.sub J).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact Fixed.add_sound hx (Fixed.neg_sound hy)

def ceilQuot (n d : ℤ) : ℤ := -((-n)/d)

theorem le_ceilQuot_mul (n : ℤ) {d : ℤ} (hd : 0 < d) :
    n ≤ ceilQuot n d * d := by
  have h := neg_le_neg (Int.ediv_mul_le (-n) hd.ne')
  simpa only [ceilQuot, neg_neg, neg_mul] using h

def productLo {p : ℕ} (I J : Fixed p) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))

def productHi {p : ℕ} (I J : Fixed p) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))

def Fixed.mul {p : ℕ} (I J : Fixed p) : Fixed p :=
  ⟨productLo I J / denom p, ceilQuot (productHi I J) (denom p)⟩

theorem Fixed.mul_sound {p : ℕ} {I J : Fixed p} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.mul J).Has (x*y) := by
  have hx' : I.raw.Has (x*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hx
  have hy' : J.raw.Has (y*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hy
  have hm : (productLo I J : ℝ) ≤ (x*(denom p : ℝ))*(y*(denom p : ℝ)) ∧
      (x*(denom p : ℝ))*(y*(denom p : ℝ)) ≤ (productHi I J : ℝ) := by
    simpa only [Box.Has, Box.mul, Fixed.raw, productLo, productHi, Rat.cast_min,
      Rat.cast_max, Rat.cast_mul, Rat.cast_intCast, Int.cast_min, Int.cast_max, Int.cast_mul]
      using Box.mul_sound hx' hy'
  have hd := denom_real_pos p
  have hl : ((productLo I J / denom p : ℤ):ℝ)*(denom p:ℝ) ≤ (productLo I J:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (productLo I J) (denom_pos p).ne'
  have hu : (productHi I J : ℝ) ≤ (ceilQuot (productHi I J) (denom p):ℝ)*(denom p:ℝ) := by
    exact_mod_cast le_ceilQuot_mul (productHi I J) (denom_pos p)
  have he : (x*(denom p : ℝ))*(y*(denom p : ℝ)) = ((x*y)*(denom p:ℝ))*(denom p:ℝ) := by ring
  rw [he] at hm
  exact ⟨(mul_le_mul_iff_of_pos_right hd).mp (hl.trans hm.1),
    (mul_le_mul_iff_of_pos_right hd).mp (hm.2.trans hu)⟩

/-- Positive reciprocals use only two endpoint divisions. -/
def Fixed.invPos {p : ℕ} (I : Fixed p) : Fixed p :=
  ⟨denom p ^ 2 / I.hi, ceilQuot (denom p^2) I.lo⟩

theorem Fixed.invPos_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    (h : 0 < I.lo) : I.invPos.Has x⁻¹ := by
  have hd := denom_real_pos p
  have hL : 0 < (I.lo:ℝ) := by exact_mod_cast h
  have hU : 0 < (I.hi:ℝ) := (hL.trans_le hx.1).trans_le hx.2
  have hUi : 0 < I.hi := by exact_mod_cast hU
  have hx₀ : 0 < x := (mul_pos_iff_of_pos_right hd).mp (hL.trans_le hx.1)
  have hlow : ((denom p^2 / I.hi : ℤ):ℝ) * (I.hi:ℝ) ≤ (denom p : ℝ)^2 := by
    exact_mod_cast Int.ediv_mul_le (denom p^(2:ℕ)) hUi.ne'
  have hhigh : (denom p:ℝ)^2 ≤ (ceilQuot (denom p^2) I.lo:ℝ) * (I.lo:ℝ) := by
    exact_mod_cast le_ceilQuot_mul (denom p^(2:ℕ)) h
  have he : (x⁻¹*(denom p:ℝ))*(x*(denom p:ℝ)) = (denom p:ℝ)^2 := by
    field_simp
  constructor
  · apply (mul_le_mul_iff_of_pos_right hU).mp
    change ((denom p^2 / I.hi : ℤ):ℝ)*(I.hi:ℝ) ≤ _
    calc
      _ ≤ (denom p:ℝ)^2 := hlow
      _ = (x⁻¹*(denom p:ℝ))*(x*(denom p:ℝ)) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.2 (by positivity)
  · apply (mul_le_mul_iff_of_pos_right hL).mp
    change _ ≤ (ceilQuot (denom p^2) I.lo:ℝ)*(I.lo:ℝ)
    calc
      _ ≤ (x⁻¹*(denom p:ℝ))*(x*(denom p:ℝ)) := mul_le_mul_of_nonneg_left hx.1 (by positivity)
      _ = (denom p:ℝ)^2 := he
      _ ≤ _ := hhigh

/-- Integer-only Horner whose pre-rounded coefficients can be shared across
all evaluations. -/
def horner {p : ℕ} (I : Fixed p) (coeff : ℕ → Fixed p) : ℕ → Fixed p
  | 0 => ⟨0,0⟩
  | n+1 => (coeff 0).add (I.mul (horner I (fun j => coeff (j+1)) n))

theorem horner_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    {coeff : ℕ → Fixed p} {c : ℕ → ℝ} (hc : ∀ j, (coeff j).Has (c j)) (n : ℕ) :
    (horner I coeff n).Has (∑ j ∈ range n, c j*x^j) := by
  induction n generalizing coeff c with
  | zero => simp [horner, Fixed.Has]
  | succ n ih =>
    rw [horner, sum_range_succ', ← add_comm]
    simp only [pow_succ, pow_zero, mul_one]
    have h := Fixed.add_sound (hc 0) (Fixed.mul_sound hx (ih fun j => hc (j+1)))
    convert h using 2
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

/-- Exact rounding of a rational constant and the corresponding real witness. -/
def fixedPoint (p : ℕ) (q : ℚ) : Fixed p := fromBox p (point q)

theorem fixedPoint_sound (p : ℕ) (q : ℚ) : (fixedPoint p q).Has (q:ℝ) :=
  fromBox_sound p (point_sound q)

def fixedPoly (p : ℕ) (I : Fixed p) (coeff : ℕ → ℚ) (n : ℕ) : Fixed p :=
  horner I (fun k => fixedPoint p (coeff k)) n

theorem fixedPoly_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    (c : ℕ → ℚ) (n : ℕ) :
    (fixedPoly p I c n).Has (∑ j ∈ range n, (c j : ℝ)*x^j) :=
  horner_sound hx (fun k => fixedPoint_sound p (c k)) n

def widen {p : ℕ} (I : Fixed p) (e : ℚ) : Fixed p :=
  I.add (fromBox p ⟨-e,e⟩)

theorem widen_sound {p : ℕ} {I : Fixed p} {x y : ℝ} {e : ℚ} (hx : I.Has x)
    (he : |y-x| ≤ (e:ℝ)) : (widen I e).Has y := by
  have he' : (⟨-e,e⟩ : Box).Has (y-x) := by
    simpa only [Box.Has, Rat.cast_neg, abs_le] using he
  simpa only [widen, add_sub_cancel] using Fixed.add_sound hx (fromBox_sound p he')

/-- The interval width can be checked directly in integer units. -/
def absMax {p : ℕ} (I : Fixed p) : ℤ := max |I.lo| |I.hi|

theorem abs_le_of_meshBound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    {r : ℤ} (h : absMax I ≤ r*denom p) : |x| ≤ (r:ℝ) := by
  have h₀ : I.raw.Has (x*(denom p:ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hx
  have h₁ := Box.absMax_sound h₀
  have h₂ : (absMax I : ℝ) ≤ (r:ℝ)*(denom p:ℝ) := by exact_mod_cast h
  simp only [Fixed.raw, absMax, Box.absMax, Rat.cast_intCast, Rat.cast_max, Rat.cast_abs,
    Int.cast_max, Int.cast_abs, abs_mul, abs_of_pos (denom_real_pos p)] at h₁ h₂
  exact (mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (h₁.trans h₂)

def cosFixed (p : ℕ) (I : Fixed p) : Fixed p :=
  widen (fixedPoly p I cosCoeff 50) trigError

def sinFixed (p : ℕ) (I : Fixed p) : Fixed p :=
  widen (fixedPoly p I sinCoeff 50) trigError

theorem cosFixed_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    (hr : absMax I ≤ 4*denom p) : (cosFixed p I).Has (Real.cos x) :=
  widen_sound (fixedPoly_sound hx cosCoeff 50)
    (trig_remainder (by exact_mod_cast abs_le_of_meshBound hx hr)).1

theorem sinFixed_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    (hr : absMax I ≤ 4*denom p) : (sinFixed p I).Has (Real.sin x) :=
  widen_sound (fixedPoly_sound hx sinCoeff 50)
    (trig_remainder (by exact_mod_cast abs_le_of_meshBound hx hr)).2

/-- The polynomial range-reduction branch is integer-only after coefficient
preparation. Repeated interval multiplication keeps the conclusion sound
even if an input enclosure straddles zero. -/
def squareTimes {p : ℕ} (I : Fixed p) : ℕ → Fixed p
  | 0 => I
  | n+1 => let Q := squareTimes I n; Q.mul Q

theorem squareTimes_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) (n : ℕ) :
    (squareTimes I n).Has (x^(2^n)) := by
  induction n with
  | zero => simpa [squareTimes] using hx
  | succ n ih =>
    rw [squareTimes, pow_succ (2 : ℕ), pow_mul, pow_two]
    exact Fixed.mul_sound ih ih

def expFixed (p : ℕ) (I : Fixed p) : Fixed p :=
  let arg := I.mul (fixedPoint p (1/32))
  squareTimes (widen (fixedPoly p arg expCoeff 19) (expError 19)) 5

theorem expFixed_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x)
    (hr : absMax I ≤ 32*denom p) : (expFixed p I).Has (Real.exp x) := by
  have hx₀ := Fixed.mul_sound hx (fixedPoint_sound p (1/32))
  have h32 : |x| ≤ 32 := by exact_mod_cast abs_le_of_meshBound hx hr
  have hsmall : |x*(↑(1/32 : ℚ) : ℝ)| ≤ 1 := by norm_num [abs_mul]; linarith
  have hH := widen_sound (fixedPoly_sound hx₀ expCoeff 19)
    (exp_remainder (n := 19) (by decide) hsmall)
  have hsq := squareTimes_sound hH 5
  unfold expFixed
  convert hsq using 1
  conv_lhs => rw [show x = (2^5 : ℕ) * (x*(↑(1/32 : ℚ) : ℝ)) by norm_num; ring]
  exact Real.exp_nat_mul _ _

end ABG4.DyadicInterval
