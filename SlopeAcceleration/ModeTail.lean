module

public import ABG4.FixedCenteredRaw

@[expose] public section

namespace ABG4.R42QuarterModeTail

open Finset Set ABG4.FixedCenteredRaw ABG4.DyadicInterval ABG4.FixedR42Inputs
  ABG4.ModalPartialJet ABG4.Periodic ABG4.CenteredModeTaylor

def modeSpan {p : ℕ} (R U V Z : Fixed p) (k : ℤ × ℤ) : ℤ :=
  (k.1.natAbs : ℤ) * absMax U + (k.2.natAbs : ℤ) * absMax V +
    ceilQuot (absMax R * absMax Z) (denom p)

def modeTerm {p : ℕ} (a : Index) (R W E U V Z : Fixed p) (k : ℤ × ℤ) : ℤ :=
  absMax W * expUnits E * (absMax R)^a.z * (modeSpan R U V Z k)^3 *
    ((k.1.natAbs : ℤ)^a.u * (k.2.natAbs : ℤ)^a.v)

def numerator {p : ℕ} (a : Index) (R W E : ℕ → Fixed p) (U V Z : Fixed p) : ℤ :=
  (shellList.map fun m => ((modeList m).map fun k => modeTerm a (R m) (W m) (E m) U V Z k).sum).sum

def modeTail {p : ℕ} (a : Index) (R W E : ℕ → Fixed p) (U V Z : Fixed p) : ℤ :=
  ceilQuot (numerator a R W E U V Z) (6 * denom p^(a.z+4))

theorem modeSpan_sound {p : ℕ} {R U V Z : Fixed p} {m : ℕ} {k : ℤ × ℤ}
    (hR : R.Has (rate m)) {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    |rate m*dz| + |(k.1:ℝ)*du+(k.2:ℝ)*dv| ≤ (modeSpan R U V Z k : ℝ)/(denom p : ℝ) := by
  let D : ℝ := denom p
  let P := ceilQuot (absMax R * absMax Z) (denom p)
  have d : 0 < D := denom_real_pos p
  have hP : (absMax R : ℝ)*(absMax Z : ℝ) ≤ (P : ℝ)*D := by
    dsimp [P, D]
    exact_mod_cast le_ceilQuot_mul (absMax R * absMax Z) (denom_pos p)
  have hdz : |rate m*dz| ≤ (P : ℝ)/D := by
    have hR0 := absUnits_sound hR
    have hZ0 := absUnits_sound hZ
    rw [abs_mul]
    calc
      _ ≤ ((absMax R : ℝ)/D)*((absMax Z : ℝ)/D) :=
        mul_le_mul hR0 hZ0 (abs_nonneg _) ((abs_nonneg _).trans hR0)
      _ = ((absMax R : ℝ)*(absMax Z : ℝ))/(D*D) := by ring
      _ ≤ ((P : ℝ)*D)/(D*D) := div_le_div_of_nonneg_right hP (mul_nonneg d.le d.le)
      _ = _ := by field_simp
  have hdu := mul_le_mul_of_nonneg_left (absUnits_sound hU) (abs_nonneg (k.1 : ℝ))
  have hdv := mul_le_mul_of_nonneg_left (absUnits_sound hV) (abs_nonneg (k.2 : ℝ))
  have hd := (abs_add_le ((k.1:ℝ)*du) ((k.2:ℝ)*dv)).trans
    (by simpa only [abs_mul] using add_le_add hdu hdv)
  calc
    _ ≤ _ := add_le_add hdz hd
    _ = _ := by
      unfold modeSpan
      push_cast
      change _ = (_ + _ + (P : ℝ)) / D
      ring

theorem rawTail_le_modeTail {p : ℕ} (a : Index) (R W E : ℕ → Fixed p)
    (hR : ∀ m ∈ shells, (R m).Has (rate m)) (hW : ∀ m ∈ shells, (W m).Has (weight m))
    {U V Z : Fixed p} {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    rawTail a du dv dz (fun m => expUpper (E m)) ≤
      (modeTail a R W E U V Z : ℝ)/(denom p : ℝ) := by
  let D : ℝ := denom p
  have d : 0 < D := denom_real_pos p
  have hE (m : ℕ) : 0 ≤ expUpper (E m) :=
    div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (E m).hi) d.le
  have hMode (m : ℕ) (hm : m ∈ shells) (k : ℤ × ℤ) :
      |weight m| * |coefficient a m k| *
        ((|rate m*dz| + |(k.1:ℝ)*du+(k.2:ℝ)*dv|)^3 * expUpper (E m)/6) ≤
      (modeTerm a (R m) (W m) (E m) U V Z k : ℝ)/(6*D^(a.z+5)) := by
    have hr := absUnits_sound (hR m hm)
    have hw := absUnits_sound (hW m hm)
    have hs := modeSpan_sound (k := k) (hR m hm) hU hV hZ
    calc
      _ ≤ ((absMax (W m) : ℝ)/D) *
          ((|(k.1:ℝ)|^a.u * |(k.2:ℝ)|^a.v) * ((absMax (R m) : ℝ)/D)^a.z) *
          (((modeSpan (R m) U V Z k : ℝ)/D)^3 * expUpper (E m)/6) := by
        simp only [coefficient, abs_mul, abs_pow]
        have _ := hE m
        have _ := (abs_nonneg _).trans hw
        have _ := (abs_nonneg _).trans hr
        gcongr
        simpa only [abs_mul] using hs
      _ = _ := by
        unfold modeTerm expUpper
        push_cast
        rw [div_pow, div_pow, pow_add D a.z 5]
        change _ = _ / (6 * (D ^ a.z * D ^ 5))
        dsimp only [D] at d ⊢
        field_simp [d.ne']
  have hExact : numerator a R W E U V Z = ∑ m ∈ shells,
      ∑ k ∈ modes m, modeTerm a (R m) (W m) (E m) U V Z k := by
    unfold numerator
    rw [shellList_sum]
    apply sum_congr rfl
    intro m hm
    exact modeList_sum (mem_shellList.mpr hm) _
  have hRound : (numerator a R W E U V Z : ℝ) ≤
      (modeTail a R W E U V Z : ℝ)*(6*D^(a.z+4)) := by
    have hPos : 0 < 6*denom p^(a.z+4) := by have := denom_pos p; positivity
    unfold modeTail
    dsimp [D]
    exact_mod_cast le_ceilQuot_mul (numerator a R W E U V Z) hPos
  calc
    _ ≤ ∑ m ∈ shells, ∑ k ∈ modes m,
        (modeTerm a (R m) (W m) (E m) U V Z k : ℝ)/(6*D^(a.z+5)) := by
      unfold rawTail
      exact sum_le_sum fun m hm => sum_le_sum fun k _ => hMode m hm k
    _ = (numerator a R W E U V Z : ℝ)/(6*D^(a.z+5)) := by
      rw [hExact]
      push_cast
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < 6*D^(a.z+5))).mpr
      calc
        _ ≤ (modeTail a R W E U V Z : ℝ)*(6*D^(a.z+4)) := hRound
        _ = _ := by
          change _ = ((modeTail a R W E U V Z : ℝ)/D)*(6*D^(a.z+5))
          rw [show a.z+5 = (a.z+4)+1 by omega, pow_succ D (a.z+4)]
          field_simp

def enclosure {p : ℕ} (J : Index → Fixed p) (a : Index) (U V Z : Fixed p)
    (R W E : ℕ → Fixed p) : Fixed p :=
  widenUnits (poly J a U V Z) (modeTail a R W E U V Z)

theorem enclosure_sound {p : ℕ} {J : Index → Fixed p} {q : Phase} {z : ℝ}
    (hJ : ∀ a, (J a).Has (raw a q z)) (a : Index) {U V Z : Fixed p} {du dv dz : ℝ}
    (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) (R W E : ℕ → Fixed p)
    (hR : ∀ m ∈ shells, (R m).Has (rate m)) (hW : ∀ m ∈ shells, (W m).Has (weight m))
    (hE : ∀ m ∈ shells, ∀ t ∈ Icc (0:ℝ) 1,
      Real.exp (rate m*z+(rate m*dz)*t) ≤ expUpper (E m)) :
    (enclosure J a U V Z R W E).Has (raw a (q.1+du,q.2+dv) (z+dz)) :=
  widenUnits_sound (poly_sound hJ a hU hV hZ)
    ((raw_centered_bound a q z du dv dz _ hE).trans (rawTail_le_modeTail a R W E hR hW hU hV hZ))

#print axioms ABG4.R42QuarterModeTail.enclosure_sound

end ABG4.R42QuarterModeTail
