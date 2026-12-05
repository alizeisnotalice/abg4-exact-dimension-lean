module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower bounds on local ball mass for a doubling measure

The same-center doubling inequality can be iterated from a ball of radius
`s * t` to an enclosing ball of radius `A * t`. The ceiling of the base-two
logarithm of `A / s` bounds the number of iterations.
-/

@[expose] public section

namespace Harmonic

open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem measure_ball_pow_two_le {μ : Measure X} {x : X} {D r : ℝ}
    (hdoub : ∀ u > 0, μ (ball x (2 * u)) ≤ ENNReal.ofReal D * μ (ball x u))
    (hr : 0 < r) (k : ℕ) :
    μ (ball x ((2 : ℝ) ^ k * r)) ≤ ENNReal.ofReal D ^ k * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    calc
      _ ≤ ENNReal.ofReal D * μ (ball x ((2 : ℝ) ^ k * r)) :=
        hdoub _ (mul_pos (pow_pos (by norm_num) _) hr)
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal D ^ k * μ (ball x r)) :=
        by gcongr
      _ = _ := by rw [pow_succ', mul_assoc]

/-- Aperture-normalized mass at a local ball, assuming the ball's mass is
carried by the aperture. The bound includes the case `D = 1`. -/
theorem localBallMassFraction_lower_bound {μ : Measure X} {x : X} {F : Set X}
    {A D s t : ℝ}
    (hF : F ⊆ ball x (A * t)) (hFpos : 0 < μ F) (hFfin : μ F ≠ ∞)
    (hlocal : μ (ball x (s * t) ∩ F) = μ (ball x (s * t)))
    (hdoub : ∀ r > 0, μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r))
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    (D * A ^ (Real.log D / Real.log 2))⁻¹ * s ^ (Real.log D / Real.log 2) ≤
      μ.real (ball x (s * t)) / μ.real F := by
  let α := Real.log D / Real.log 2
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hAs : 0 < A / s := div_pos hApos hs
  have hAs1 : 1 ≤ A / s := (one_le_div hs).mpr (hs1.trans hA)
  let k := ⌈Real.logb 2 (A / s)⌉₊
  have hRadius : A * t ≤ (2 : ℝ) ^ k * (s * t) := by
    have hScale : A / s ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) hAs).mp (Nat.le_ceil _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hScale) ht.le
  have hMass : μ F ≤ ENNReal.ofReal D ^ k * μ (ball x (s * t)) :=
    (measure_mono (hF.trans (ball_subset_ball hRadius))).trans
      (measure_ball_pow_two_le hdoub (mul_pos hs ht) k)
  have hlocalFin : μ (ball x (s * t)) ≠ ∞ := by
    rw [← hlocal]
    exact measure_ne_top_of_subset inter_subset_right hFfin
  have hMassReal : μ.real F ≤ D ^ k * μ.real (ball x (s * t)) := by
    have hprodFin : ENNReal.ofReal D ^ k * μ (ball x (s * t)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hlocalFin
    have h := ENNReal.toReal_mono hprodFin hMass
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hDpos.le] using h
  have hCeil : (k : ℝ) ≤ Real.logb 2 (A / s) + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hAs1)).le
  have hExponent : D ^ Real.logb 2 (A / s) = (A / s) ^ α := by
    rw [Real.rpow_def_of_pos hDpos, Real.rpow_def_of_pos hAs, Real.logb]
    congr 1
    dsimp [α]
    ring
  have hPow : D ^ k ≤ D * A ^ α / s ^ α := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ D ^ (Real.logb 2 (A / s) + 1) := Real.rpow_le_rpow_of_exponent_le hD hCeil
      _ = _ := by
        rw [Real.rpow_add_one hDpos.ne', hExponent, Real.div_rpow hApos.le hs.le]
        ring
  have hFreal : 0 < μ.real F := ENNReal.toReal_pos hFpos.ne' hFfin
  have hAα : 0 < A ^ α := Real.rpow_pos_of_pos hApos _
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs _
  have hC : 0 < D * A ^ α := mul_pos hDpos hAα
  have hBound :
      μ.real F ≤ (D * A ^ α / s ^ α) * μ.real (ball x (s * t)) :=
    hMassReal.trans (mul_le_mul_of_nonneg_right hPow ENNReal.toReal_nonneg)
  change (D * A ^ α)⁻¹ * s ^ α ≤ μ.real (ball x (s * t)) / μ.real F
  apply (le_div_iff₀ hFreal).mpr
  calc
    _ ≤ ((D * A ^ α)⁻¹ * s ^ α) *
        ((D * A ^ α / s ^ α) * μ.real (ball x (s * t))) :=
      mul_le_mul_of_nonneg_left hBound (mul_nonneg (inv_nonneg.mpr hC.le) hsα.le)
    _ = _ := by field_simp [hC.ne', hsα.ne']

/-- The same estimate for the normalized restriction of the measure to the aperture. -/
theorem normalized_localBallMass_lower_bound [OpensMeasurableSpace X]
    {μ : Measure X} {x : X} {F : Set X} {A D s t : ℝ}
    (hF : F ⊆ ball x (A * t)) (hFpos : 0 < μ F) (hFfin : μ F ≠ ∞)
    (hlocal : μ (ball x (s * t) ∩ F) = μ (ball x (s * t)))
    (hdoub : ∀ r > 0, μ (ball x (2 * r)) ≤ ENNReal.ofReal D * μ (ball x r))
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    (D * A ^ (Real.log D / Real.log 2))⁻¹ * s ^ (Real.log D / Real.log 2) ≤
      ((μ F)⁻¹ • μ.restrict F).real (ball x (s * t)) := by
  have hRestrict : μ.real (ball x (s * t) ∩ F) = μ.real (ball x (s * t)) :=
    congrArg ENNReal.toReal hlocal
  calc
    _ ≤ μ.real (ball x (s * t)) / μ.real F :=
      localBallMassFraction_lower_bound hF hFpos hFfin hlocal hdoub hA hD hs hs1 ht
    _ = _ := by
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
        measureReal_restrict_apply measurableSet_ball, hRestrict, inv_mul_eq_div]
      rfl

/-- When the same-center doubling constant is one, the local ball carries the
entire aperture mass. -/
theorem localBallMassFraction_eq_one_of_doubling_one
    {μ : Measure X} {x : X} {F : Set X} {A s t : ℝ}
    (hF : F ⊆ ball x (A * t)) (hFpos : 0 < μ F) (hFfin : μ F ≠ ∞)
    (hlocal : μ (ball x (s * t) ∩ F) = μ (ball x (s * t)))
    (hdoub : ∀ r > 0, μ (ball x (2 * r)) ≤ μ (ball x r))
    (hA : 1 ≤ A) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    μ.real (ball x (s * t)) / μ.real F = 1 := by
  have hFreal : 0 < μ.real F := ENNReal.toReal_pos hFpos.ne' hFfin
  apply le_antisymm
  · have hRestrict : μ.real (ball x (s * t) ∩ F) = μ.real (ball x (s * t)) :=
      congrArg ENNReal.toReal hlocal
    apply (div_le_one hFreal).mpr
    rw [← hRestrict]
    exact measureReal_mono inter_subset_right hFfin
  · have hdoub' : ∀ r > 0,
        μ (ball x (2 * r)) ≤ ENNReal.ofReal 1 * μ (ball x r) := by
      simpa only [ENNReal.ofReal_one, one_mul] using hdoub
    simpa only [Real.log_one, zero_div, Real.rpow_zero, mul_one, inv_one, one_mul] using
      localBallMassFraction_lower_bound hF hFpos hFfin hlocal hdoub' hA le_rfl hs hs1 ht

end Harmonic
