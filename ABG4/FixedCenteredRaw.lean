module

public import ABG4.CenteredModeTaylor
public import ABG4.FixedHessianReplay
public import ABG4.FixedR42Inputs

@[expose] public section

namespace ABG4.FixedCenteredRaw

open Finset Set
open ABG4.CenteredModeTaylor ABG4.DyadicInterval ABG4.ModalPartialJet ABG4.Periodic
open ABG4.FixedR42Inputs

/-- Outward integer division retains the fixed mesh. -/
def divConst {p : ℕ} (I : Fixed p) (n : ℤ) : Fixed p :=
  ⟨I.lo / n, ceilQuot I.hi n⟩

theorem divConst_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) {n : ℤ} (hn : 0 < n) :
    (divConst I n).Has (x / (n : ℝ)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : ((I.lo / n : ℤ) : ℝ) * (n : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast Int.ediv_mul_le I.lo hn.ne'
  have hu : (I.hi : ℝ) ≤ (ceilQuot I.hi n : ℝ) * (n : ℝ) := by
    exact_mod_cast le_ceilQuot_mul I.hi hn
  have he : x / (n : ℝ) * (denom p : ℝ) = x * (denom p : ℝ) / (n : ℝ) := by ring
  simpa only [divConst, Fixed.Has, he] using And.intro
    ((le_div_iff₀ hnr).mpr (hl.trans hx.1)) ((div_le_iff₀ hnr).mpr (hx.2.trans hu))

private theorem sq_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) :
    (ABG4.FixedHessianReplay.sq I).Has (x^2) := by
  let lo := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo^2) (I.hi^2)
  let hi := max (I.lo^2) (I.hi^2)
  have hw := ABG4.RealInterval.Box.sq_sound (I := I.raw) (x := x * (denom p : ℝ)) (by
    simpa only [Fixed.Has, Fixed.raw, ABG4.RealInterval.Box.Has, Rat.cast_intCast] using hx)
  have hsq : (lo : ℝ) ≤ (x*(denom p : ℝ))^2 ∧ (x*(denom p : ℝ))^2 ≤ (hi : ℝ) := by
    simpa [lo, hi, Fixed.raw, ABG4.RealInterval.Box.sq, ABG4.RealInterval.Box.Has, apply_ite] using hw
  have h₀ : ((lo / denom p : ℤ) : ℝ) * (denom p : ℝ) ≤ (lo : ℝ) := by
    exact_mod_cast Int.ediv_mul_le lo (denom_pos p).ne'
  have h₁ : (hi : ℝ) ≤ (ceilQuot hi (denom p) : ℝ) * (denom p : ℝ) := by
    exact_mod_cast le_ceilQuot_mul hi (denom_pos p)
  rw [show (x*(denom p : ℝ))^2 = (x^2*(denom p : ℝ))*(denom p : ℝ) by ring] at hsq
  exact ⟨(mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (h₀.trans hsq.1),
    (mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (hsq.2.trans h₁)⟩

/-- Integer execution of the signed quadratic Taylor polynomial. The input jet
already sums the center contributions before multiplying by the increments. -/
def poly {p : ℕ} (J : Index → Fixed p) (a : Index) (U V Z : Fixed p) : Fixed p :=
  let sq := ABG4.FixedHessianReplay.sq
  let r := (J a).add (U.mul (J a.upU))
  let r := r.add (V.mul (J a.upV))
  let r := r.add (Z.mul (J a.upZ))
  let r := r.add (divConst ((sq U).mul (J a.upU.upU)) 2)
  let r := r.add (divConst ((sq V).mul (J a.upV.upV)) 2)
  let r := r.add (divConst ((sq Z).mul (J a.upZ.upZ)) 2)
  let r := r.add ((U.mul V).mul (J a.upU.upV))
  let r := r.add ((U.mul Z).mul (J a.upU.upZ))
  r.add ((V.mul Z).mul (J a.upV.upZ))

theorem poly_sound {p : ℕ} {J : Index → Fixed p} {F : Index → ℝ}
    (hJ : ∀ a, (J a).Has (F a)) (a : Index) {U V Z : Fixed p} {du dv dz : ℝ}
    (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    (poly J a U V Z).Has (centeredPoly F a du dv dz) := by
  have A := Fixed.add_sound (hJ a) (Fixed.mul_sound hU (hJ a.upU))
  have B := Fixed.add_sound A (Fixed.mul_sound hV (hJ a.upV))
  have C := Fixed.add_sound B (Fixed.mul_sound hZ (hJ a.upZ))
  have D := Fixed.add_sound C (divConst_sound (Fixed.mul_sound (sq_sound hU) (hJ a.upU.upU))
    (by decide : 0 < (2 : ℤ)))
  have E := Fixed.add_sound D (divConst_sound (Fixed.mul_sound (sq_sound hV) (hJ a.upV.upV))
    (by decide : 0 < (2 : ℤ)))
  have H := Fixed.add_sound E (divConst_sound (Fixed.mul_sound (sq_sound hZ) (hJ a.upZ.upZ))
    (by decide : 0 < (2 : ℤ)))
  have I := Fixed.add_sound H (Fixed.mul_sound (Fixed.mul_sound hU hV) (hJ a.upU.upV))
  have K := Fixed.add_sound I (Fixed.mul_sound (Fixed.mul_sound hU hZ) (hJ a.upU.upZ))
  have L := Fixed.add_sound K (Fixed.mul_sound (Fixed.mul_sound hV hZ) (hJ a.upV.upZ))
  simpa only [poly, centeredPoly, Int.cast_ofNat] using L

def maxFrequency : ℕ → ℕ
  | 1 => 2
  | 3 => 3
  | 4 => 4
  | 7 => 5
  | 9 | 12 => 6
  | 13 => 7
  | 16 | 19 => 8
  | 21 => 9
  | _ => 0

set_option maxRecDepth 20000 in
theorem maxFrequency_bound : ∀ m ∈ shells, ∀ k ∈ modes m,
    k.1.natAbs+k.2.natAbs ≤ maxFrequency m := by decide

set_option maxRecDepth 20000 in
theorem maxFrequency_attained : ∀ m ∈ shells, ∃ k ∈ modes m,
    k.1.natAbs+k.2.natAbs = maxFrequency m := by decide

/-- The checked representative list retains every absolute-mode multiplicity. -/
def horizontalMoment (m : ℕ) (a : Index) : ℕ :=
  ((modeList m).map fun k => k.1.natAbs^a.u*k.2.natAbs^a.v).sum

theorem horizontalMoment_eq (m : ℕ) (hm : m ∈ shells) (a : Index) :
    horizontalMoment m a = ∑ k ∈ modes m, k.1.natAbs^a.u*k.2.natAbs^a.v := by
  exact modeList_sum (mem_shellList.mpr hm) _

/-- Each field is an integer numerator, with a common mesh implicit in the
input and output. Weight and exponential are kept as one exact product. -/
structure TailShell where
  weightExp : ℤ
  rateAbs : ℤ
  span : ℤ
deriving Repr, DecidableEq

structure TailData (p : ℕ) where
  terms : Array TailShell
deriving Repr, DecidableEq

def TailData.entry {p : ℕ} (B : TailData p) (m : ℕ) : TailShell :=
  B.terms[m]?.getD ⟨0,0,0⟩

def expUnits {p : ℕ} (I : Fixed p) : ℤ := max 0 I.hi

noncomputable def expUpper {p : ℕ} (I : Fixed p) : ℝ := (expUnits I : ℝ)/(denom p : ℝ)

def shellSpan {p : ℕ} (R U V Z : Fixed p) (m : ℕ) : ℤ :=
  (maxFrequency m : ℤ) * max (absMax U) (absMax V) +
    ceilQuot (absMax R * absMax Z) (denom p)

def prepareTail {p : ℕ} (R W E : ℕ → Fixed p) (U V Z : Fixed p) : TailData p :=
  ⟨Array.ofFn (n := 22) fun m : Fin 22 =>
    if (m.val : ℕ) ∈ shellList then
      ⟨absMax (W m.val) * expUnits (E m.val), absMax (R m.val), shellSpan (R m.val) U V Z m.val⟩
    else ⟨0,0,0⟩⟩

private theorem shell_lt22 : ∀ m ∈ shells, m < 22 := by decide

theorem prepareTail_entry {p : ℕ} (R W E : ℕ → Fixed p) (U V Z : Fixed p)
    (m : ℕ) (hm : m ∈ shells) :
    (prepareTail R W E U V Z).entry m =
      ⟨absMax (W m) * expUnits (E m), absMax (R m), shellSpan (R m) U V Z m⟩ := by
  simp [prepareTail, TailData.entry, shell_lt22 m hm, mem_shellList.mpr hm]

/-- The common denominator is applied once, after exact summation over shells.
The result is an outward upper endpoint in the original mesh units. -/
def tailNumerator {p : ℕ} (B : TailData p) (a : Index) : ℤ :=
  (shellList.map fun m =>
    let T := B.entry m
    T.weightExp * T.rateAbs^a.z * T.span^3 * (horizontalMoment m a : ℤ)).sum

theorem tailNumerator_eq {p : ℕ} (B : TailData p) (a : Index) :
    tailNumerator B a = ∑ m ∈ shells,
      let T := B.entry m
      T.weightExp * T.rateAbs^a.z * T.span^3 * (horizontalMoment m a : ℤ) := shellList_sum _

def fixedTail {p : ℕ} (B : TailData p) (a : Index) : ℤ :=
  ceilQuot (tailNumerator B a) (6 * denom p^(a.z+4))

theorem absUnits_sound {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) :
    |x| ≤ (absMax I : ℝ)/(denom p : ℝ) := by
  have hx : I.raw.Has (x*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, ABG4.RealInterval.Box.Has, Rat.cast_intCast] using h
  apply (le_div_iff₀ (denom_real_pos p)).mpr
  simpa only [Fixed.raw, absMax, ABG4.RealInterval.Box.absMax, Rat.cast_intCast, Rat.cast_abs,
    Rat.cast_max, Int.cast_max, Int.cast_abs, abs_mul, abs_of_pos (denom_real_pos p)]
    using ABG4.RealInterval.Box.absMax_sound hx

theorem expUpper_sound {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) : x ≤ expUpper I := by
  apply (le_div_iff₀ (denom_real_pos p)).mpr
  exact h.2.trans (by exact_mod_cast le_max_right (0 : ℤ) I.hi)

private theorem cast_natAbs_real (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
  calc
    _ = ((j.natAbs : ℤ) : ℝ) := by simp
    _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]

theorem shellSpan_sound {p : ℕ} {R U V Z : Fixed p} {m : ℕ} {k : ℤ × ℤ}
    (hm : m ∈ shells) (hk : k ∈ modes m) (hR : R.Has (rate m))
    {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    |rate m*dz| + |(k.1:ℝ)*du+(k.2:ℝ)*dv| ≤ (shellSpan R U V Z m : ℝ)/(denom p : ℝ) := by
  let D := (denom p : ℝ)
  let A := ((max (absMax U) (absMax V) : ℤ) : ℝ)
  have d : 0 < D := denom_real_pos p
  have hA : 0 ≤ A := by
    dsimp [A, absMax]
    exact_mod_cast ((abs_nonneg U.lo).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hU' : |du| ≤ A/D := (absUnits_sound hU).trans
    ((div_le_div_iff_of_pos_right d).mpr (by dsimp [A]; exact_mod_cast le_max_left (absMax U) (absMax V)))
  have hV' : |dv| ≤ A/D := (absUnits_sound hV).trans
    ((div_le_div_iff_of_pos_right d).mpr (by dsimp [A]; exact_mod_cast le_max_right (absMax U) (absMax V)))
  have hUV : |(k.1:ℝ)*du+(k.2:ℝ)*dv| ≤ ((maxFrequency m : ℕ) : ℝ)*A/D := by
    have cap : |(k.1:ℝ)| + |(k.2:ℝ)| ≤ (maxFrequency m : ℝ) := by
      rw [← cast_natAbs_real, ← cast_natAbs_real, ← Nat.cast_add]
      exact_mod_cast maxFrequency_bound m hm k hk
    calc
      _ ≤ |(k.1:ℝ)| * |du| + |(k.2:ℝ)| * |dv| := by
        simpa only [abs_mul] using (abs_add_le ((k.1:ℝ)*du) ((k.2:ℝ)*dv))
      _ ≤ |(k.1:ℝ)| * (A/D) + |(k.2:ℝ)| * (A/D) :=
        add_le_add (mul_le_mul_of_nonneg_left hU' (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hV' (abs_nonneg _))
      _ = (|(k.1:ℝ)| + |(k.2:ℝ)|)*(A/D) := by ring
      _ ≤ (maxFrequency m : ℝ)*(A/D) := mul_le_mul_of_nonneg_right cap (div_nonneg hA d.le)
      _ = _ := by ring
  let P := ceilQuot (absMax R * absMax Z) (denom p)
  have hP : (absMax R : ℝ)*(absMax Z : ℝ) ≤ (P : ℝ)*D := by
    dsimp [P, D]
    exact_mod_cast le_ceilQuot_mul (absMax R * absMax Z) (denom_pos p)
  have hZ' : |rate m*dz| ≤ (P : ℝ)/D := by
    have hR0 := absUnits_sound hR
    have hZ0 := absUnits_sound hZ
    rw [abs_mul]
    calc
      _ ≤ ((absMax R : ℝ)/D)*((absMax Z : ℝ)/D) :=
        mul_le_mul hR0 hZ0 (abs_nonneg _) ((abs_nonneg _).trans hR0)
      _ = ((absMax R : ℝ)*(absMax Z : ℝ))/(D*D) := by ring
      _ ≤ ((P : ℝ)*D)/(D*D) := div_le_div_of_nonneg_right hP (mul_nonneg d.le d.le)
      _ = _ := by field_simp
  have H := add_le_add hZ' hUV
  change _ ≤ (((maxFrequency m : ℤ)*(max (absMax U) (absMax V))+P : ℤ):ℝ)/D
  push_cast
  have hAC : A = max (absMax U : ℝ) (absMax V : ℝ) := by simp [A]
  rw [hAC] at H
  convert H using 1
  ring

/-- The third-order majorant groups the exact horizontal moments while
using one dominating phase and height span for each shell. -/
theorem rawTail_le_grouped (a : Index) (du dv dz : ℝ) (E R W S : ℕ → ℝ)
    (hE : ∀ m ∈ shells, 0 ≤ E m)
    (hR : ∀ m ∈ shells, |rate m| ≤ R m) (hW : ∀ m ∈ shells, |weight m| ≤ W m)
    (hS : ∀ m ∈ shells, ∀ k ∈ modes m,
      |rate m*dz|+|(k.1:ℝ)*du+(k.2:ℝ)*dv| ≤ S m) :
    rawTail a du dv dz E ≤ ∑ m ∈ shells,
      W m * E m * (R m)^a.z * (S m)^3 * (horizontalMoment m a : ℝ) / 6 := by
  unfold rawTail
  apply sum_le_sum
  intro m hm
  let Q (k : ℤ × ℤ) : ℝ := |(k.1:ℝ)|^a.u * |(k.2:ℝ)|^a.v
  let C := W m * E m * (R m)^a.z * (S m)^3 / 6
  have hMoment : (∑ k ∈ modes m, Q k) = (horizontalMoment m a : ℝ) := by
    rw [horizontalMoment_eq m hm a, Nat.cast_sum]
    simp only [Q, Nat.cast_mul, Nat.cast_pow, cast_natAbs_real]
  calc
    _ ≤ ∑ k ∈ modes m, C * Q k := by
      apply sum_le_sum
      intro k hk
      simp only [coefficient, abs_mul, abs_pow]
      unfold C Q
      calc
        _ = |weight m| * E m * |rate m|^a.z *
          (|rate m*dz|+|(k.1:ℝ)*du+(k.2:ℝ)*dv|)^3 / 6 *
          (|(k.1:ℝ)|^a.u * |(k.2:ℝ)|^a.v) := by simp only [abs_mul]; ring
        _ ≤ _ := by
          have h₀ := hW m hm
          have h₁ := hE m hm
          have h₂ := hR m hm
          have h₃ := hS m hm k hk
          have h₀' := (abs_nonneg _).trans h₀
          have h₂' := (abs_nonneg _).trans h₂
          gcongr
    _ = _ := by rw [← Finset.mul_sum, hMoment]; unfold C; ring

theorem rawTail_le_fixedTail {p : ℕ} (a : Index) (R W E : ℕ → Fixed p)
    (hR : ∀ m ∈ shells, (R m).Has (rate m)) (hW : ∀ m ∈ shells, (W m).Has (weight m))
    {U V Z : Fixed p} {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    rawTail a du dv dz (fun m => expUpper (E m)) ≤
      (fixedTail (prepareTail R W E U V Z) a : ℝ)/(denom p : ℝ) := by
  let D := (denom p : ℝ)
  let B := prepareTail R W E U V Z
  have d : 0 < D := denom_real_pos p
  have hGrouped := rawTail_le_grouped a du dv dz (fun m => expUpper (E m))
    (fun m => (absMax (R m) : ℝ)/D) (fun m => (absMax (W m) : ℝ)/D)
    (fun m => (shellSpan (R m) U V Z m : ℝ)/D)
    (fun m _ => div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (E m).hi) d.le)
    (fun m hm => absUnits_sound (hR m hm)) (fun m hm => absUnits_sound (hW m hm))
    (fun m hm k hk => shellSpan_sound hm hk (hR m hm) hU hV hZ)
  have hRounded : (tailNumerator B a : ℝ) ≤ (fixedTail B a : ℝ)*(6*D^(a.z+4)) := by
    have hPos : 0 < 6*denom p^(a.z+4) := by have := denom_pos p; positivity
    unfold fixedTail
    dsimp [D]
    exact_mod_cast le_ceilQuot_mul (tailNumerator B a) hPos
  have hFactor : 0 < 6*D^(a.z+5) := by positivity
  calc
    _ ≤ _ := hGrouped
    _ = (tailNumerator B a : ℝ)/(6*D^(a.z+5)) := by
      rw [tailNumerator_eq]
      push_cast
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro m hm
      dsimp only [B]
      rw [prepareTail_entry R W E U V Z m hm]
      unfold expUpper
      simp only [Int.cast_mul]
      change _/D * (_/D) * (_/D)^a.z * (_/D)^3 * _ / 6 = _ * (6*D^(a.z+5))⁻¹
      rw [div_pow, div_pow, pow_add D a.z 5]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hFactor).mpr
      calc
        _ ≤ (fixedTail B a : ℝ)*(6*D^(a.z+4)) := hRounded
        _ = _ := by
          change _ = ((fixedTail B a : ℝ)/D)*(6*D^(a.z+5))
          rw [show a.z+5 = (a.z+4)+1 by omega, pow_succ D (a.z+4)]
          calc
            _ = (fixedTail B a : ℝ)*(6*D^(a.z+4))*D/D := by rw [mul_div_cancel_right₀ _ d.ne']
            _ = _ := by ring

/-- Symmetric widening by a number of integer mesh units. -/
def widenUnits {p : ℕ} (I : Fixed p) (e : ℤ) : Fixed p := ⟨I.lo-e,I.hi+e⟩

theorem widenUnits_sound {p : ℕ} {I : Fixed p} {x y : ℝ} (hx : I.Has x) {e : ℤ}
    (he : |y-x| ≤ (e : ℝ)/(denom p : ℝ)) : (widenUnits I e).Has y := by
  have h := (le_div_iff₀ (denom_real_pos p)).mp he
  rw [← abs_of_pos (denom_real_pos p), ← abs_mul, sub_mul, abs_le] at h
  simp only [widenUnits, Fixed.Has, Int.cast_sub, Int.cast_add]
  constructor <;> linarith [hx.1, hx.2, h.1, h.2]

def enclosure {p : ℕ} (J : Index → Fixed p) (B : TailData p) (a : Index) (U V Z : Fixed p) : Fixed p :=
  widenUnits (poly J a U V Z) (fixedTail B a)

theorem enclosure_sound {p : ℕ} {J : Index → Fixed p} {q : Phase} {z : ℝ}
    (hJ : ∀ a, (J a).Has (raw a q z)) (a : Index) {U V Z : Fixed p} {du dv dz : ℝ}
    (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) (R W E : ℕ → Fixed p)
    (hR : ∀ m ∈ shells, (R m).Has (rate m)) (hW : ∀ m ∈ shells, (W m).Has (weight m))
    (hE : ∀ m ∈ shells, ∀ t ∈ Icc (0:ℝ) 1,
      Real.exp (rate m*z+(rate m*dz)*t) ≤ expUpper (E m)) :
    (enclosure J (prepareTail R W E U V Z) a U V Z).Has (raw a (q.1+du,q.2+dv) (z+dz)) :=
  widenUnits_sound (poly_sound hJ a hU hV hZ)
    ((raw_centered_bound a q z du dv dz _ hE).trans (rawTail_le_fixedTail a R W E hR hW hU hV hZ))

/-- An exponential enclosure at the slab floor supplies the segment majorant. -/
theorem expUpper_of_floor {p : ℕ} (m : ℕ) {I : Fixed p} {lo z dz : ℝ}
    (hI : I.Has (Real.exp (rate m*lo))) (h₀ : lo ≤ z) (h₁ : lo ≤ z+dz) :
    ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ expUpper I := by
  intro t ht
  have h : lo ≤ z+dz*t := by
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₀)]
  have hr : rate m ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  refine (Real.exp_le_exp.mpr ?_).trans (expUpper_sound hI)
  convert mul_le_mul_of_nonpos_left h hr using 1
  ring

end ABG4.FixedCenteredRaw
