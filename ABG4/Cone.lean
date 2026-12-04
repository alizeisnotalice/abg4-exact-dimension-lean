module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic

@[expose] public section
namespace ABG4.Cone
open Polynomial
open scoped Polynomial

/-- An explicit angular supersolution on t=(1-cos θ)/(2b), b=41/50. -/
noncomputable def barrierPolynomial : ℝ[X] :=
  C (1/100000000) * (C 100000000 - (
    C 61500820*X^1 +
    C 15759791*X^2 +
    C 7538525*X^3 +
    C 4346483*X^4 +
    C 2744403*X^5 +
    C 1828482*X^6 +
    C 1262230*X^7 +
    C 893534*X^8 +
    C 644513*X^9 +
    C 471696*X^10 +
    C 349238*X^11 +
    C 261025*X^12 +
    C 196631*X^13 +
    C 1197015*X^14))

noncomputable def q (t : ℝ) := barrierPolynomial.eval t

theorem angular_range {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    502807/50000000 ≤ q t ∧ q t ≤ 1 := by
  simp [q,barrierPolynomial]
  have hpow (n : ℕ) : t^n ≤ 1 := pow_le_one₀ h0 h1
  constructor
  · linarith [hpow 1, hpow 2, hpow 3, hpow 4, hpow 5, hpow 6, hpow 7, hpow 8, hpow 9, hpow 10, hpow 11, hpow 12, hpow 13, hpow 14]
  · have hpos (n : ℕ) : 0 ≤ t^n := pow_nonneg h0 n
    linarith [hpos 1, hpos 2, hpos 3, hpos 4, hpos 5, hpos 6, hpos 7, hpos 8, hpos 9, hpos 10, hpos 11, hpos 12, hpos 13, hpos 14]

/-- The angular Laplacian plus the radial eigenvalue (1/2)(3/2). -/
noncomputable def angularOperator (t : ℝ) : ℝ :=
  (50*t/41-t^2)*deriv (deriv q) t + (50/41-2*t)*deriv q t + (3/4)*q t

theorem angular_supersolution {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    angularOperator t ≤ 0 := by
  have d1 : deriv q = fun x => barrierPolynomial.derivative.eval x := by
    funext x
    exact barrierPolynomial.deriv
  have identity : angularOperator t =
      -((164000*t^0 +
        164700*t^1 +
        164949*t^2 +
        166975*t^3 +
        168169*t^4 +
        169209*t^5 +
        173270*t^6 +
        169170*t^7 +
        165810*t^8 +
        183219*t^9 +
        182368*t^10 +
        172050*t^11 +
        170275*t^12 +
        167770*t^13)+41077963755*(1-t)*t^13)/(164*100000000) := by
    rw [angularOperator,d1,barrierPolynomial.derivative.deriv]
    simp [q,barrierPolynomial, Polynomial.derivative_mul]
    ring
  rw [identity]
  have ht : 0 ≤ 1-t := sub_nonneg.mpr h1
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem shell_contraction : (200:ℚ)/8^12 < 1/2^28 := by norm_num

end ABG4.Cone
