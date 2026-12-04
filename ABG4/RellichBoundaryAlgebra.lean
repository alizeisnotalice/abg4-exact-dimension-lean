module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace ABG4.Periodic

/-- The vertical Rellich field dotted with the downward graph conormal
`(p₁, p₂, -1)`. -/
theorem rellich_boundary_conormal_flux (p₁ p₂ v₁ v₂ a : ℝ) :
    p₁ * (-2 * a * v₁) + p₂ * (-2 * a * v₂) - (v₁ ^ 2 + v₂ ^ 2 + a ^ 2 - 2 * a ^ 2) =
      a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂) := by
  ring

/-- The lower graph flux equals the rescaled vertical energy minus the squared
horizontal derivatives of the trace. -/
theorem rellich_boundary_flux_identity (p₁ p₂ v₁ v₂ a : ℝ) :
    a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂) =
      a ^ 2 * (Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2)) ^ 2 -
        (v₁ + a * p₁) ^ 2 - (v₂ + a * p₂) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- For a graph of slope at most one, the surface energy is controlled by the
lower Rellich flux and the horizontal derivatives of the trace. -/
theorem rellich_boundary_energy_le (p₁ p₂ v₁ v₂ a : ℝ)
    (hp : p₁ ^ 2 + p₂ ^ 2 ≤ 1) :
    Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + a ^ 2) ≤
      4 * (a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂)) +
        8 * ((v₁ + a * p₁) ^ 2 + (v₂ + a * p₂) ^ 2) := by
  have hJ : Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · linarith
  have hq : 0 ≤ v₁ ^ 2 + v₂ ^ 2 + a ^ 2 := by positivity
  have hsq : 0 ≤ (v₁ + 2 * a * p₁) ^ 2 + (v₂ + 2 * a * p₂) ^ 2 + a ^ 2 := by
    positivity
  calc
    Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + a ^ 2)
        ≤ 2 * (v₁ ^ 2 + v₂ ^ 2 + a ^ 2) := mul_le_mul_of_nonneg_right hJ hq
    _ ≤ 4 * (a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂)) +
        8 * ((v₁ + a * p₁) ^ 2 + (v₂ + a * p₂) ^ 2) := by
      nlinarith only [hsq]

/-- The boundary energy estimate with a nonnegative cutoff. -/
theorem rellich_boundary_weighted_energy_le (p₁ p₂ v₁ v₂ a η : ℝ)
    (hp : p₁ ^ 2 + p₂ ^ 2 ≤ 1) (hη : 0 ≤ η) :
    η * (Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2 + a ^ 2)) ≤
      η * (4 * (a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂)) +
        8 * ((v₁ + a * p₁) ^ 2 + (v₂ + a * p₂) ^ 2)) :=
  mul_le_mul_of_nonneg_left (rellich_boundary_energy_le p₁ p₂ v₁ v₂ a hp) hη

/-- The flux per unit surface area written using the outward normal component
`α` and the vertical component `κ` of the tangential projection. -/
theorem rellich_normal_tangent_flux_identity (p₁ p₂ v₁ v₂ a : ℝ) :
    let J := Real.sqrt (1 + p₁ ^ 2 + p₂ ^ 2)
    let b := 1 / J
    let α := (p₁ * v₁ + p₂ * v₂ - a) / J
    let κ := a + b * α
    let q := v₁ ^ 2 + v₂ ^ 2 + a ^ 2
    (a ^ 2 - v₁ ^ 2 - v₂ ^ 2 - 2 * a * (p₁ * v₁ + p₂ * v₂)) / J =
      b * α ^ 2 - b * (q - α ^ 2) - 2 * α * κ := by
  dsimp only
  ring

/-- The Rellich quadratic form in the unit normal and tangential components.
Here `b` is the positive vertical component of the upward normal and `κ` is
the vertical component of the tangential gradient of norm `t`. The outward
normal derivative is `α`. -/
theorem rellich_normal_tangent_lower_bound (b α t κ : ℝ)
    (hb : 1 / Real.sqrt 2 ≤ b) (hb₁ : b ≤ 1) (ht : 0 ≤ t) (hκ : |κ| ≤ t) :
    α ^ 2 / (2 * Real.sqrt 2) - 4 * t ^ 2 ≤ b * α ^ 2 - b * t ^ 2 - 2 * α * κ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hsle : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have h3b : 2 ≤ 3 * b := by
    have hbprod := (div_le_iff₀ hs).mp hb
    nlinarith only [hbprod, mul_le_mul_of_nonneg_left hsle hbpos.le]
  have hnormal : α ^ 2 / (2 * Real.sqrt 2) ≤ b * α ^ 2 / 2 := by
    calc
      α ^ 2 / (2 * Real.sqrt 2) = (1 / Real.sqrt 2) * α ^ 2 / 2 := by
        field_simp
      _ ≤ b * α ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg α)) (by norm_num)
  have hcross : 2 * α * κ ≤ b * α ^ 2 / 2 + 2 * κ ^ 2 / b := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    rw [mul_add, mul_div_cancel₀ _ hbpos.ne']
    nlinarith only [sq_nonneg (b * α - 2 * κ)]
  have hκsq : κ ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs κ]
    exact pow_le_pow_left₀ (abs_nonneg κ) hκ 2
  have hκbound : 2 * κ ^ 2 / b ≤ 3 * t ^ 2 := by
    apply (div_le_iff₀ hbpos).mpr
    calc
      2 * κ ^ 2 ≤ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hκsq (by norm_num)
      _ ≤ (3 * b) * t ^ 2 := mul_le_mul_of_nonneg_right h3b (sq_nonneg t)
      _ = 3 * t ^ 2 * b := by ring
  have htbound : b * t ^ 2 ≤ t ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₁ (pow_nonneg ht 2)
  linarith only [hnormal, hcross, hκbound, htbound]

/-- Subtracting the normal projection makes the gradient orthogonal to the
downward graph conormal. -/
theorem graph_tangent_projection_orthogonal (p₁ p₂ v₁ v₂ a : ℝ) :
    let d := 1 + p₁ ^ 2 + p₂ ^ 2
    let k := a - p₁ * v₁ - p₂ * v₂
    p₁ * (v₁ + k * p₁ / d) + p₂ * (v₂ + k * p₂ / d) - (a - k / d) = 0 := by
  dsimp only
  have hd : 1 + p₁ ^ 2 + p₂ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The squared norm of the tangential projection is the full energy minus the
squared normal component. Here the downward conormal is `(p₁, p₂, -1)`. -/
theorem graph_tangent_projection_energy (p₁ p₂ v₁ v₂ a : ℝ) :
    let d := 1 + p₁ ^ 2 + p₂ ^ 2
    let k := a - p₁ * v₁ - p₂ * v₂
    (v₁ + k * p₁ / d) ^ 2 + (v₂ + k * p₂ / d) ^ 2 + (a - k / d) ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 + a ^ 2 - k ^ 2 / d := by
  dsimp only
  have hd : 1 + p₁ ^ 2 + p₂ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The squared norm of the tangential projection is at most the sum of the
squared horizontal derivatives of the trace, with no slope restriction. -/
theorem graph_tangent_projection_energy_le (p₁ p₂ v₁ v₂ a : ℝ) :
    v₁ ^ 2 + v₂ ^ 2 + a ^ 2 - (a - p₁ * v₁ - p₂ * v₂) ^ 2 / (1 + p₁ ^ 2 + p₂ ^ 2) ≤
      (v₁ + a * p₁) ^ 2 + (v₂ + a * p₂) ^ 2 := by
  have hd : 0 < 1 + p₁ ^ 2 + p₂ ^ 2 := by positivity
  apply (le_of_sub_nonneg ?_)
  have hgap :
      (v₁ + a * p₁) ^ 2 + (v₂ + a * p₂) ^ 2 -
        (v₁ ^ 2 + v₂ ^ 2 + a ^ 2 -
          (a - p₁ * v₁ - p₂ * v₂) ^ 2 / (1 + p₁ ^ 2 + p₂ ^ 2)) =
      (p₁ * (v₁ + a * p₁) + p₂ * (v₂ + a * p₂)) ^ 2 / (1 + p₁ ^ 2 + p₂ ^ 2) := by
    field_simp
    ring
  rw [hgap]
  positivity

end ABG4.Periodic
