module

public import ABG4.DyadicInterval

@[expose] public section

namespace ABG4.FixedExprLog

open ABG4.DyadicInterval ABG4.RealInterval Finset

/-- Round a ratio onto the shared mesh using two integer divisions. -/
def ratio (p : ℕ) (n d : ℤ) : Fixed p :=
  ⟨n*denom p/d, ceilQuot (n*denom p) d⟩

theorem ratio_sound (p : ℕ) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (ratio p n d).Has ((n : ℝ)/(d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : ((n*denom p/d : ℤ) : ℝ)*(d : ℝ) ≤ (n : ℝ)*(denom p : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (n*denom p) hd.ne'
  have hu : (n : ℝ)*(denom p : ℝ) ≤ (ceilQuot (n*denom p) d : ℝ)*(d : ℝ) := by
    exact_mod_cast le_ceilQuot_mul (n*denom p) hd
  unfold ratio Fixed.Has
  push_cast
  rw [show (n : ℝ)/(d : ℝ)*(denom p : ℝ) =
    ((n : ℝ)*(denom p : ℝ))/(d : ℝ) by simp only [div_eq_mul_inv]; ring]
  exact ⟨(le_div_iff₀ hd').mpr hl, (div_le_iff₀ hd').mpr hu⟩

def error (p : ℕ) : ℤ := ceilQuot (denom p) (4*3^43)

def logPoly (p : ℕ) (a : Fixed p) : Fixed p :=
  let P := DyadicInterval.horner (a.mul a) (fun j => ratio p 1 (2*(j : ℤ)+1)) 22
  let t := (a.add a).mul P
  ⟨t.lo - error p, t.hi + error p⟩

private theorem error_sound (p : ℕ) :
    (logError 22 : ℝ)*(denom p : ℝ) ≤ (error p : ℝ) := by
  have he : (logError 22 : ℝ) = 1 / (4*3^43) := by norm_num [logError]
  rw [he, show (1 : ℝ)/(4*3^43)*(denom p : ℝ) =
    (denom p : ℝ)/(4*3^43) by simp only [div_eq_mul_inv]; ring]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast le_ceilQuot_mul (denom p) (by norm_num : (0 : ℤ) < 4*3^43)

private theorem logPoly_sound {p : ℕ} {N D : ℤ} (hD : 0 < D)
    (h₀ : D ≤ N) (h₁ : N ≤ 2*D) :
    (logPoly p (ratio p (N-D) (N+D))).Has (Real.log ((N : ℝ)/(D : ℝ))) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hND : 0 < N+D := by omega
  let q := (N : ℝ)/(D : ℝ)
  let x := (q-1)/(q+1)
  have hq₀ : 1 ≤ q := (le_div_iff₀ hD').mpr (by simpa using (show (D:ℝ) ≤ (N:ℝ) by exact_mod_cast h₀))
  have hq₁ : q ≤ 2 := (div_le_iff₀ hD').mpr (by exact_mod_cast h₁)
  have hx : (ratio p (N-D) (N+D)).Has x := by
    have hd : ((N:ℝ)+(D:ℝ)) ≠ 0 := by exact_mod_cast hND.ne'
    have hl := ratio_sound p (N-D) hND
    push_cast at hl
    convert hl using 1
    dsimp [x, q]
    field_simp
  have hs : ((ratio p (N-D) (N+D)).mul (ratio p (N-D) (N+D))).Has (x^2) := by
    rw [pow_two]
    exact Fixed.mul_sound hx hx
  have hc (j : ℕ) : (ratio p 1 (2*(j : ℤ)+1)).Has (↑(logCoeff j) : ℝ) := by
    simpa [logCoeff] using ratio_sound p 1 (d := 2*(j : ℤ)+1) (by positivity)
  have H := Fixed.mul_sound (Fixed.add_sound hx hx) (DyadicInterval.horner_sound hs hc 22)
  have hR := log_remainder 22 hq₀ hq₁
  change |Real.log q - 2*x*(∑ i ∈ range 22, (logCoeff i : ℝ)*(x^2)^i)| ≤ _ at hR
  have hR₀ := (abs_le.mp hR).1
  have hR₁ := (abs_le.mp hR).2
  unfold logPoly Fixed.Has
  push_cast
  rw [← two_mul] at H
  constructor
  · have hh := mul_le_mul_of_nonneg_right hR₀ (denom_real_pos p).le
    linarith only [H.1, hh, error_sound p]
  · have hh := mul_le_mul_of_nonneg_right hR₁ (denom_real_pos p).le
    linarith only [H.2, hh, error_sound p]

def logOfTwo (p : ℕ) : Fixed p := logPoly p (ratio p 1 3)

theorem logOfTwo_sound (p : ℕ) : (logOfTwo p).Has (Real.log 2) := by
  simpa [logOfTwo] using
    (logPoly_sound (p := p) (N := 2) (D := 1) (by decide) (by decide) (by decide))

def scaleInt {p : ℕ} (k : ℤ) (I : Fixed p) : Fixed p :=
  if 0 ≤ k then ⟨k*I.lo,k*I.hi⟩ else ⟨k*I.hi,k*I.lo⟩

private theorem scaleInt_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) (k : ℤ) :
    (scaleInt k I).Has ((k : ℝ)*x) := by
  unfold scaleInt
  split
  · rename_i h
    have h' : 0 ≤ (k : ℝ) := by exact_mod_cast h
    simpa only [Fixed.Has, Int.cast_mul, mul_assoc] using And.intro
      (mul_le_mul_of_nonneg_left hx.1 h') (mul_le_mul_of_nonneg_left hx.2 h')
  · rename_i h
    have h' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    simpa only [Fixed.Has, Int.cast_mul, mul_assoc] using And.intro
      (mul_le_mul_of_nonpos_left hx.2 h') (mul_le_mul_of_nonpos_left hx.1 h')

def mantissaNum (n e : ℤ) : ℤ :=
  if 0 ≤ e then n else n*2^e.natAbs

def mantissaDen (p : ℕ) (e : ℤ) : ℤ :=
  if 0 ≤ e then denom p*2^e.natAbs else denom p

private theorem mantissaDen_pos (p : ℕ) (e : ℤ) : 0 < mantissaDen p e := by
  unfold mantissaDen
  split
  · exact mul_pos (denom_pos p) (by positivity)
  · exact denom_pos p

private theorem mantissa_spec (p : ℕ) (n e : ℤ) :
    ((mantissaNum n e : ℝ)/(mantissaDen p e : ℝ))*(2 : ℝ)^e =
      (n : ℝ)/(denom p : ℝ) := by
  cases e with
  | ofNat k =>
    have hk : 0 ≤ (k : ℤ) := by positivity
    change ((mantissaNum n (k : ℤ) : ℝ)/(mantissaDen p (k : ℤ) : ℝ))*(2 : ℝ)^(k : ℤ) = _
    simp [mantissaNum, mantissaDen, hk, zpow_natCast]
    field_simp [denom_real_pos p |>.ne']
  | negSucc k =>
    simp [mantissaNum, mantissaDen, zpow_negSucc, Int.cast_pow]
    field_simp [denom_real_pos p |>.ne']

/-- Bit length proposes the binary exponent. The integer inequalities on the
exact mantissa are checked before applying the Taylor bound. -/
def endpoint (p : ℕ) (lnTwo : Fixed p) (n : ℤ) : Option (Fixed p) :=
  let e := (n.natAbs.log2 : ℤ) - p
  let N := mantissaNum n e
  let D := mantissaDen p e
  if D ≤ N ∧ N ≤ 2*D then
    some ((logPoly p (ratio p (N-D) (N+D))).add (scaleInt e lnTwo))
  else none

theorem endpoint_sound {p : ℕ} {lnTwo : Fixed p} (hln : lnTwo.Has (Real.log 2))
    {n : ℤ} {B : Fixed p} (hB : endpoint p lnTwo n = some B) :
    B.Has (Real.log ((n : ℝ)/(denom p : ℝ))) := by
  unfold endpoint at hB
  dsimp only at hB
  split at hB
  · rename_i hc
    cases hB
    let e := (n.natAbs.log2 : ℤ) - p
    let N := mantissaNum n e
    let D := mantissaDen p e
    have hD := mantissaDen_pos p e
    have hN : 0 < N := hD.trans_le hc.1
    have hq : 0 < (N : ℝ)/(D : ℝ) := div_pos (by exact_mod_cast hN) (by exact_mod_cast hD)
    have hpow : 0 < (2 : ℝ)^e := by positivity
    have hh := Fixed.add_sound (logPoly_sound (p := p) hD hc.1 hc.2) (scaleInt_sound hln e)
    rwa [← Real.log_zpow, ← Real.log_mul hq.ne' hpow.ne', mantissa_spec] at hh
  · contradiction

/-- Bound logarithm by evaluating it at each endpoint of the input interval. -/
def logFixed {p : ℕ} (lnTwo I : Fixed p) : Option (Fixed p) :=
  (endpoint p lnTwo I.lo).bind fun L =>
    (endpoint p lnTwo I.hi).map fun U => ⟨L.lo, U.hi⟩

theorem logFixed_sound {p : ℕ} {lnTwo I B : Fixed p} {x : ℝ}
    (hln : lnTwo.Has (Real.log 2)) (hx : I.Has x) (h : logFixed lnTwo I = some B) :
    B.Has (Real.log x) := by
  obtain ⟨L,hL,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨U,hU,rfl⟩ := Option.map_eq_some_iff.mp h
  have HL := endpoint_sound hln hL
  have HU := endpoint_sound hln hU
  have h₀ : 0 < (I.lo : ℝ)/(denom p : ℝ) := by
    unfold endpoint at hL
    dsimp only at hL
    split at hL
    · rename_i hc
      rw [← mantissa_spec p I.lo ((I.lo.natAbs.log2 : ℤ) - p)]
      have hD := mantissaDen_pos p ((I.lo.natAbs.log2 : ℤ) - p)
      have hN := hD.trans_le hc.1
      exact mul_pos (div_pos (by exact_mod_cast hN) (by exact_mod_cast hD)) (by positivity)
    · contradiction
  have hd := denom_real_pos p
  have hxl := (div_le_iff₀ hd).mpr hx.1
  have hxu := (le_div_iff₀ hd).mpr hx.2
  exact ⟨HL.1.trans (mul_le_mul_of_nonneg_right (Real.log_le_log h₀ hxl) hd.le),
    (mul_le_mul_of_nonneg_right (Real.log_le_log (h₀.trans_le hxl) hxu) hd.le).trans HU.2⟩

end ABG4.FixedExprLog
