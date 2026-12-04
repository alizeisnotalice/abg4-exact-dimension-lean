module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

@[expose] public section

namespace ABG4.RealInterval
open Finset

/-- Exact rational endpoints. A reversed pair denotes the empty interval. -/
structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

def Box.Has (I : Box) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (q : ℚ) : Box := ⟨q,q⟩

def Box.add (I J : Box) : Box := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Box.neg (I : Box) : Box := ⟨-I.hi,-I.lo⟩

def Box.sub (I J : Box) : Box := I.add J.neg

def Box.mul (I J : Box) : Box :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
    max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩

def Box.inv (I : Box) : Box := ⟨I.hi⁻¹,I.lo⁻¹⟩

def Box.div (I J : Box) : Box := I.mul J.inv

def Box.sq (I : Box) : Box :=
  ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo^2) (I.hi^2),
    max (I.lo^2) (I.hi^2)⟩

def Box.absMax (I : Box) : ℚ := max |I.lo| |I.hi|

def Box.widen (I : Box) (err : ℚ) : Box := I.add ⟨-err,err⟩

/-- One dyadic scale shared by all operation results in a certificate. -/
def scale (precision : ℕ) : ℚ := 2^precision

def Box.round (I : Box) (precision : ℕ) : Box :=
  ⟨(⌊I.lo * scale precision⌋ : ℚ) / scale precision,
    (⌈I.hi * scale precision⌉ : ℚ) / scale precision⟩

theorem point_sound (q : ℚ) : (point q).Has (q : ℝ) := ⟨le_rfl,le_rfl⟩

theorem Box.Has.of_le {I J : Box} {x : ℝ} (h : I.Has x)
    (hl : J.lo ≤ I.lo) (hu : I.hi ≤ J.hi) : J.Has x :=
  ⟨(Rat.cast_le.mpr hl).trans h.1, h.2.trans (Rat.cast_le.mpr hu)⟩

theorem Box.add_sound {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.add J).Has (x+y) := by
  simpa only [Box.Has, Box.add, Rat.cast_add] using
    ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Box.neg_sound {I : Box} {x : ℝ} (h : I.Has x) : I.neg.Has (-x) := by
  simpa only [Box.Has, Box.neg, Rat.cast_neg] using
    ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem Box.sub_sound {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.sub J).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact I.add_sound hx (J.neg_sound hy)

private theorem mul_order {a l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    min (a*l) (a*u) ≤ a*x ∧ a*x ≤ max (a*l) (a*u) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hu ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu ha),
      (mul_le_mul_of_nonpos_left hl ha).trans (le_max_left _ _)⟩

theorem Box.mul_sound {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) :
    (I.mul J).Has (x*y) := by
  simp only [Box.Has, Box.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hL := mul_order (a := (I.lo : ℝ)) hy.1 hy.2
  have hU := mul_order (a := (I.hi : ℝ)) hy.1 hy.2
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (hL.1.trans (mul_le_mul_of_nonneg_right hx.1 hy)),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (hU.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hU.1.trans (mul_le_mul_of_nonpos_right hx.2 hy)),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans (hL.2.trans (le_max_left _ _))⟩

theorem Box.inv_sound {I : Box} {x : ℝ} (hx : I.Has x) (h : 0 < I.lo ∨ I.hi < 0) :
    I.inv.Has x⁻¹ := by
  simp only [Box.Has, Box.inv, Rat.cast_inv]
  rcases h with h | h
  · have hL : 0 < (I.lo : ℝ) := by exact_mod_cast h
    exact ⟨inv_anti₀ (hL.trans_le hx.1) hx.2, inv_anti₀ hL hx.1⟩
  · have hU : (I.hi : ℝ) < 0 := by exact_mod_cast h
    have hx' : x < 0 := hx.2.trans_lt hU
    exact ⟨(inv_le_inv_of_neg hU hx').2 hx.2, (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).2 hx.1⟩

theorem Box.div_sound {I J : Box} {x y : ℝ} (hx : I.Has x) (hy : J.Has y)
    (h : 0 < J.lo ∨ J.hi < 0) : (I.div J).Has (x/y) := by
  rw [div_eq_mul_inv]
  exact I.mul_sound hx (J.inv_sound hy h)

theorem Box.sq_sound {I : Box} {x : ℝ} (hx : I.Has x) : I.sq.Has (x^2) := by
  simp only [Box.Has, Box.sq, Rat.cast_max, Rat.cast_pow]
  constructor
  · split_ifs with hc
    · push_cast
      positivity
    · simp only [Rat.cast_min, Rat.cast_pow]
      by_cases h : 0 ≤ I.hi
      · have hl : 0 < (I.lo : ℝ) := by
          exact Rat.cast_pos.mpr (lt_of_not_ge (fun h' => hc ⟨h',h⟩))
        exact (min_le_left _ _).trans (pow_le_pow_left₀ hl.le hx.1 2)
      · have hu : (I.hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge h)
        have hh := pow_le_pow_left₀ (neg_nonneg.mpr hu) (neg_le_neg hx.2) 2
        simp only [neg_sq] at hh
        exact (min_le_right _ _).trans hh
  · rcases le_total 0 x with h | h
    · exact (pow_le_pow_left₀ h hx.2 2).trans (le_max_right _ _)
    · have hh := pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg hx.1) 2
      simp only [neg_sq] at hh
      exact hh.trans (le_max_left _ _)

theorem Box.absMax_sound {I : Box} {x : ℝ} (hx : I.Has x) : |x| ≤ (I.absMax : ℝ) := by
  simp only [Box.absMax, Rat.cast_max, Rat.cast_abs]
  rw [abs_le]
  exact ⟨(neg_le_neg ((neg_le_abs _).trans (le_max_left _ _))).trans (by simpa using hx.1),
    hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem Box.widen_sound {I : Box} {x y : ℝ} {e : ℚ} (hx : I.Has x)
    (h : |y-x| ≤ (e : ℝ)) : (I.widen e).Has y := by
  have h' : (⟨-e,e⟩ : Box).Has (y-x) := by
    simpa only [Box.Has, Rat.cast_neg, abs_le] using h
  simpa [Box.widen] using I.add_sound hx h'

theorem Box.round_sound {I : Box} {x : ℝ} (h : I.Has x) (p : ℕ) : (I.round p).Has x := by
  apply h.of_le
  · exact (div_le_iff₀ (by unfold scale; positivity)).mpr (Int.floor_le _)
  · exact (le_div_iff₀ (by unfold scale; positivity)).mpr (Int.le_ceil _)

/-- The witness gives the squared inequalities needed to trust an external
square-root proposal. -/
theorem sqrt_sound {I J : Box} {x : ℝ} (hx : I.Has x)
    (hI : 0 ≤ I.lo) (hJlo : 0 ≤ J.lo) (hJhi : 0 ≤ J.hi)
    (hl : J.lo^2 ≤ I.lo) (hh : I.hi ≤ J.hi^2) : J.Has (Real.sqrt x) := by
  have h₀ : 0 ≤ x := (Rat.cast_nonneg.mpr hI).trans hx.1
  have hs := Real.sq_sqrt h₀
  constructor
  · apply (sq_le_sq₀ (Rat.cast_nonneg.mpr hJlo) (Real.sqrt_nonneg _)).mp
    rw [hs]
    exact ((by exact_mod_cast hl : (J.lo : ℝ)^2 ≤ (I.lo : ℝ)).trans hx.1)
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr hJhi)).mp
    rw [hs]
    exact hx.2.trans (by exact_mod_cast hh)

def piBox : Box := ⟨3.14159265358979323846, 3.14159265358979323847⟩

theorem piBox_sound : piBox.Has Real.pi := by
  constructor
  · exact (show (piBox.lo : ℝ) = 3.14159265358979323846 by norm_num [piBox]).le.trans
      Real.pi_gt_d20.le
  · exact Real.pi_lt_d20.le.trans
      (show (piBox.hi : ℝ) = 3.14159265358979323847 by norm_num [piBox]).ge

/-- Horner evaluation with fixed outward rounding at every step. Unrounded
rational inputs are allowed, so the same evaluator accepts exact coefficients. -/
def horner (p : ℕ) (I : Box) (c : ℕ → ℚ) : ℕ → Box
  | 0 => point 0
  | n+1 => ((point (c 0)).add (I.mul (horner p I (fun j => c (j+1)) n))).round p

theorem horner_sound {I : Box} {x : ℝ} (hx : I.Has x) (p n : ℕ) (c : ℕ → ℚ) :
    (horner p I c n).Has (∑ j ∈ range n, (c j : ℝ)*x^j) := by
  induction n generalizing c with
  | zero => simpa [horner] using point_sound 0
  | succ n ih =>
    rw [horner, sum_range_succ', ← add_comm]
    simp only [pow_succ, pow_zero, mul_one]
    have H := (point (c 0)).add_sound (point_sound (c 0))
      (I.mul_sound hx (ih (fun j => c (j+1))))
    apply Box.round_sound
    convert H using 2
    · rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring

def expCoeff (k : ℕ) : ℚ := 1/k.factorial

def expError (n : ℕ) : ℚ := 2/n.factorial

/-- The degree-18 exponential enclosure after range reduction has an error
at most 2/19!, via the complex exponential remainder theorem. -/
theorem exp_remainder {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - ∑ j ∈ range n, (expCoeff j : ℝ)*x^j| ≤ (expError n : ℝ) := by
  have hb : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have he := Complex.exp_bound' hb
  have hc :
      |Real.exp x - ∑ j ∈ range n, (expCoeff j : ℝ)*x^j| ≤ |x|^n/(n.factorial : ℝ)*2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, ← Complex.ofReal_sub, expCoeff, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, one_div_mul_eq_div] using he
  calc
    _ ≤ |x|^n/(n.factorial : ℝ)*2 := hc
    _ ≤ (expError n : ℝ) := by
      norm_num [expError, div_mul_eq_mul_div]
      gcongr
      simpa using (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) (abs_nonneg x) hx)
        (show (0 : ℝ) ≤ 2 by norm_num))

def squareTimes (p : ℕ) (I : Box) : ℕ → Box
  | 0 => I
  | n+1 => ((squareTimes p I n).sq).round p

theorem squareTimes_sound {I : Box} {x : ℝ} (hx : I.Has x) (p n : ℕ) :
    (squareTimes p I n).Has (x^(2^n)) := by
  induction n with
  | zero => simpa [squareTimes] using hx
  | succ n ih =>
    rw [squareTimes, pow_succ (2 : ℕ), pow_mul]
    exact Box.round_sound (Box.sq_sound ih) p

def expBox (p : ℕ) (I : Box) : Box :=
  let arg := (I.mul (point (1/32))).round p
  let small := ((horner p arg expCoeff 19).widen (expError 19)).round p
  squareTimes p small 5

theorem expBox_sound {I : Box} {x : ℝ} (hx : I.Has x) (p : ℕ)
    (h : I.absMax ≤ 32) : (expBox p I).Has (Real.exp x) := by
  have h32 : |x| ≤ 32 := (I.absMax_sound hx).trans (by exact_mod_cast h)
  have hsmall : |x*(↑(1/32 : ℚ) : ℝ)| ≤ 1 := by
    norm_num [abs_mul]
    linarith
  have hx₀ := Box.round_sound (I.mul_sound hx (point_sound (1/32))) p
  have hH := Box.widen_sound (horner_sound hx₀ p 19 expCoeff)
    (exp_remainder (n := 19) (by decide) hsmall)
  have hsq := squareTimes_sound (Box.round_sound hH p) p 5
  unfold expBox
  convert hsq using 1
  conv_lhs => rw [show x = (2^5 : ℕ) * (x*(↑(1/32 : ℚ) : ℝ)) by norm_num; ring]
  exact Real.exp_nat_mul _ _

def cosCoeff (k : ℕ) : ℚ :=
  (if k%4 = 0 then 1 else if k%4 = 2 then -1 else 0) / k.factorial

def sinCoeff (k : ℕ) : ℚ :=
  (if k%4 = 1 then 1 else if k%4 = 3 then -1 else 0) / k.factorial

private theorem cosCoeff_eq (k : ℕ) :
    (cosCoeff k : ℝ) = (Complex.I^k).re/k.factorial := by
  rw [Complex.I_pow_eq_pow_mod]
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : k % 4 <;> norm_num [cosCoeff, h]

private theorem sinCoeff_eq (k : ℕ) :
    (sinCoeff k : ℝ) = (Complex.I^k).im/k.factorial := by
  rw [Complex.I_pow_eq_pow_mod]
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : k % 4 <;> norm_num [sinCoeff, h]

def trigError : ℚ := 2*4^50/(50 : ℕ).factorial

/-- Taking real and imaginary parts of the exponential Taylor polynomial
produces the two trigonometric polynomials. The common error is 2·4^50/50!. -/
theorem trig_remainder {x : ℝ} (hx : |x| ≤ 4) :
    (|Real.cos x - ∑ j ∈ range 50, (cosCoeff j : ℝ)*x^j| ≤ (trigError : ℝ)) ∧
    (|Real.sin x - ∑ j ∈ range 50, (sinCoeff j : ℝ)*x^j| ≤ (trigError : ℝ)) := by
  let z := (x : ℂ) * Complex.I
  have hn : ‖z‖ = |x| := by simp [z, Real.norm_eq_abs]
  have hb : ‖z‖ / (51 : ℝ) ≤ 1/2 := by rw [hn]; linarith
  let R := Complex.exp z - ∑ j ∈ range 50, z^j/(j.factorial : ℂ)
  have hR : ‖R‖ ≤ (trigError : ℝ) := by
    change ‖Complex.exp z - _‖ ≤ _
    calc
      _ ≤ ‖z‖^50/(50 : ℕ).factorial*2 := Complex.exp_bound' (n := 50) hb
      _ ≤ (trigError : ℝ) := by
        rw [hn]
        simp only [trigError, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
          Rat.cast_natCast]
        rw [div_mul_eq_mul_div, mul_comm (|x|^50) 2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 50) (by positivity))
          (by positivity)
  have eR : (Complex.exp z).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
  have eI : (Complex.exp z).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  have cR (k : ℕ) : (z^k / (k.factorial : ℂ)).re = (cosCoeff k : ℝ)*x^k := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, mul_comm (↑(x^k) : ℂ) (Complex.I^k),
      Complex.div_natCast_re, Complex.re_mul_ofReal, cosCoeff_eq]
    ring
  have cI (k : ℕ) : (z^k / (k.factorial : ℂ)).im = (sinCoeff k : ℝ)*x^k := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, mul_comm (↑(x^k) : ℂ) (Complex.I^k),
      Complex.div_natCast_im, Complex.im_mul_ofReal, sinCoeff_eq]
    ring
  constructor
  · simpa only [R, Complex.sub_re, Complex.re_sum, eR, cR] using
      (Complex.abs_re_le_norm R).trans hR
  · simpa only [R, Complex.sub_im, Complex.im_sum, eI, cI] using
      (Complex.abs_im_le_norm R).trans hR

def cosBox (p : ℕ) (I : Box) : Box :=
  ((horner p I cosCoeff 50).widen trigError).round p

def sinBox (p : ℕ) (I : Box) : Box :=
  ((horner p I sinCoeff 50).widen trigError).round p

theorem cosBox_sound {I : Box} {x : ℝ} (hx : I.Has x) (p : ℕ)
    (h : I.absMax ≤ 4) : (cosBox p I).Has (Real.cos x) :=
  Box.round_sound (Box.widen_sound (horner_sound hx p 50 cosCoeff)
    (trig_remainder ((I.absMax_sound hx).trans (by exact_mod_cast h))).1) p

theorem sinBox_sound {I : Box} {x : ℝ} (hx : I.Has x) (p : ℕ)
    (h : I.absMax ≤ 4) : (sinBox p I).Has (Real.sin x) :=
  Box.round_sound (Box.widen_sound (horner_sound hx p 50 sinCoeff)
    (trig_remainder ((I.absMax_sound hx).trans (by exact_mod_cast h))).2) p

def logCoeff (k : ℕ) : ℚ := 1/(2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

/-- The positive mantissa uses the odd series at a=(q-1)/(q+1).
The error is geometric. At n=22 it is smaller than 10⁻²¹. -/
theorem log_remainder (n : ℕ) {q : ℝ} (hq₀ : 1 ≤ q) (hq₁ : q ≤ 2) :
    let a := (q-1)/(q+1)
    |Real.log q - (2*a)*(∑ j ∈ range n, (logCoeff j : ℝ)*(a^2)^j)| ≤
      (logError n : ℝ) := by
  dsimp only
  let a := (q-1)/(q+1)
  change |Real.log q - (2*a)*(∑ j ∈ range n, (logCoeff j : ℝ)*(a^2)^j)| ≤ _
  have hp : 0 < q+1 := by linarith
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) hp.le
  have ha₁ : a ≤ 1/3 := (div_le_iff₀ hp).2 (by linarith)
  have ha : |a| < 1 := by rw [abs_of_nonneg ha₀]; linarith
  have hlog : (1+a)/(1-a) = q := by
    have hn : 1-a ≠ 0 := by linarith
    apply (div_eq_iff hn).mpr
    unfold a
    field_simp
    ring
  have hP :
      (2*a)*(∑ j ∈ range n, (logCoeff j : ℝ)*(a^2)^j) =
      2*(∑ j ∈ range n, a^(2*j+1)/(2*j+1)) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [logCoeff, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, pow_succ, pow_mul]
    ring
  rw [hP]
  have H := Real.sum_range_sub_log_div_le ha n
  rw [hlog, abs_of_nonneg ha₀] at H
  have H₂ := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ 2 by norm_num)
  have h₂ : |(2:ℝ)| = 2 := by norm_num
  rw [← h₂, ← abs_mul] at H₂
  have hAbs :
      2*((1/2) * Real.log q - ∑ i ∈ range n, a^(2*i+1)/(2*i+1)) =
        Real.log q - 2*(∑ i ∈ range n, a^(2*i+1)/(2*i+1)) := by ring
  calc
    _ ≤ 2*(a^(2*n+1)/(1-a^2)) := by simpa only [h₂, hAbs] using H₂
    _ ≤ (logError n : ℝ) := by
      simp only [logError, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_one, Rat.cast_ofNat]
      rw [← mul_div_assoc]
      gcongr

def logMantissa (p n : ℕ) (q : ℚ) : Box :=
  let a := (q-1)/(q+1)
  let poly := horner p (point (a^2)) logCoeff n
  (((point (2*a)).mul poly).widen (logError n)).round p

theorem logMantissa_sound {q : ℚ} (h₀ : 1 ≤ q) (h₁ : q ≤ 2) (p n : ℕ) :
    (logMantissa p n q).Has (Real.log (q : ℝ)) := by
  let a := (q-1)/(q+1)
  have hp := horner_sound (point_sound (a^2)) p n logCoeff
  have hm := Box.mul_sound (point_sound (2*a)) hp
  have he := log_remainder n (q := (q : ℝ)) (by exact_mod_cast h₀) (by exact_mod_cast h₁)
  have hh := Box.widen_sound hm (y := Real.log (q:ℝ)) (e := logError n) (by
    dsimp [a] at he ⊢
    push_cast
    exact he)
  exact Box.round_sound hh p

def mantissa (q : ℚ) (exponent : ℤ) : ℚ := q/2^exponent

/-- The exponent is a proposed integer. Its only trust condition is the
two rational inequalities bracketing the resulting mantissa. -/
def logAt (p n : ℕ) (q : ℚ) (exponent : ℤ) : Box :=
  ((logMantissa p n (mantissa q exponent)).add
    ((point exponent).mul (logMantissa p n 2))).round p

theorem logAt_sound {q : ℚ} {e : ℤ} (h₀ : 1 ≤ mantissa q e) (h₁ : mantissa q e ≤ 2)
    (p n : ℕ) : (logAt p n q e).Has (Real.log (q:ℝ)) := by
  let m := mantissa q e
  have h₀R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h₀
  have h₂ : 0 < (2:ℝ)^e := by positivity
  have hM : 0 < (m:ℝ) := by linarith
  have hmul : (q:ℝ) = (m:ℝ)*2^e := by
    simp only [m, mantissa, Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat]
    exact (div_mul_cancel₀ _ h₂.ne').symm
  have hl : Real.log (q:ℝ) = Real.log (m:ℝ) + (e:ℝ)*Real.log 2 := by
    rw [hmul, Real.log_mul hM.ne' h₂.ne', Real.log_zpow]
  rw [hl]
  have he := Box.mul_sound (point_sound (e:ℚ)) (logMantissa_sound (q := 2)
    (by decide) (by decide) p n)
  have hsum := Box.add_sound (logMantissa_sound h₀ h₁ p n) he
  simpa only [logAt, m, Rat.cast_ofNat, Rat.cast_intCast] using Box.round_sound hsum p

def logBox (p n : ℕ) (I : Box) (loExp hiExp : ℤ) : Box :=
  ⟨(logAt p n I.lo loExp).lo, (logAt p n I.hi hiExp).hi⟩

theorem logBox_sound {I : Box} {x : ℝ} (hx : I.Has x) (p n : ℕ) {l u : ℤ}
    (hl₀ : 1 ≤ mantissa I.lo l) (hl₁ : mantissa I.lo l ≤ 2)
    (hu₀ : 1 ≤ mantissa I.hi u) (hu₁ : mantissa I.hi u ≤ 2) :
    (logBox p n I l u).Has (Real.log x) := by
  have h₀ : (0 : ℝ) < (I.lo : ℝ) := by
    have h := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hl₀
    exact Rat.cast_pos.mpr ((div_pos_iff_of_pos_right (by positivity)).mp h)
  exact ⟨(logAt_sound hl₀ hl₁ p n).1.trans (Real.log_le_log h₀ hx.1),
    (Real.log_le_log (h₀.trans_le hx.1) hx.2).trans (logAt_sound hu₀ hu₁ p n).2⟩

/-- The integer square root produces a one-unit dyadic bracket. -/
def sqrtNatBox (p m : ℕ) : Box :=
  let t := Nat.sqrt (m*(2^p)^2)
  ⟨t / scale p, (t+1 : ℕ) / scale p⟩

theorem sqrtNatBox_sound (p m : ℕ) : (sqrtNatBox p m).Has (Real.sqrt (m:ℝ)) := by
  let s : ℕ := 2^p
  let t := Nat.sqrt (m*s^2)
  have h₀ : (t:ℚ)^2 ≤ (m:ℚ)*(s:ℚ)^2 := by exact_mod_cast Nat.sqrt_le' (m*s^2)
  have h₁ : (m:ℚ)*(s:ℚ)^2 ≤ (↑(t+1):ℚ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (m*s^2)).le
  have hs : scale p = (s:ℚ) := by simp [scale,s]
  have hs₀ : (0:ℚ) < scale p := by unfold scale; positivity
  apply sqrt_sound (I := point (m:ℚ))
  · simpa using point_sound (m:ℚ)
  · simp [point]
  · unfold sqrtNatBox
    positivity
  · unfold sqrtNatBox
    positivity
  · change ((t : ℚ)/scale p)^2 ≤ (m:ℚ)
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hs₀)).mpr (hs.symm ▸ h₀)
  · change (m:ℚ) ≤ (((t+1 : ℕ):ℚ)/scale p)^2
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hs₀)).mpr (hs.symm ▸ h₁)

/-- Sum the rational endpoints of a finite family. -/
def sumBox {ι : Type*} (s : Finset ι) (f : ι → Box) : Box :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem sumBox_sound {ι : Type*} {s : Finset ι} {f : ι → Box} {g : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Has (g i)) : (sumBox s f).Has (∑ i ∈ s, g i) := by
  simp only [Box.Has, sumBox, Rat.cast_sum]
  exact ⟨sum_le_sum (fun i hi => (h i hi).1), sum_le_sum (fun i hi => (h i hi).2)⟩

end ABG4.RealInterval
