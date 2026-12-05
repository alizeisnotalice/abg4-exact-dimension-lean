module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scalar bounds for fluxes near polyhedral edges and vertices

The cylindrical edge area contributes one radial power. Integrating the
squared gradient bound along the edge gives an interval power integral, with
a logarithm when the edge exponent is critical. The spherical vertex area
contributes two radial powers.
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Set
open scoped Topology

private theorem tendsto_rpow_right_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ x ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).continuousWithinAt
    (s := Ioi (0 : ℝ))
  simpa [ContinuousWithinAt, Real.zero_rpow hs.ne'] using h

/-- The weighted power integral tends to zero if both endpoint powers
are positive. At exponent `-1` the integral is logarithmic. -/
theorem tendsto_weighted_intervalIntegral_rpow {a b R : ℝ} (ha : 0 < a)
    (hab : 0 < a + b + 1) (hR : 0 < R) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ a * (∫ t in ρ..R, t ^ b)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hb : b = -1
  · subst b
    have h := ((tendsto_rpow_right_zero ha).const_mul (Real.log R)).sub
      (tendsto_log_mul_rpow_nhdsGT_zero ha)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ρ hρ
    symm
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos hρ hR, Real.log_div hR.ne' (ne_of_gt hρ),
      mul_sub, mul_comm (ρ ^ a) (Real.log R), mul_comm (ρ ^ a) (Real.log ρ)]
  · have h := (((tendsto_rpow_right_zero ha).const_mul (R ^ (b + 1))).sub
      (tendsto_rpow_right_zero hab)).div_const (b + 1)
    simp only [mul_zero, sub_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ρ hρ
    symm
    rw [integral_rpow (Or.inr ⟨hb, notMem_uIcc_of_lt hρ hR⟩),
      ← mul_div_assoc, mul_sub, ← Real.rpow_add hρ, ← add_assoc, mul_comm (ρ ^ a)]

/-- The edge-tube expression vanishes when the wedge exponent exceeds `1/2`
and the vertex decay exponent is positive. -/
theorem tendsto_edgeTubePowerFlux {α β R : ℝ} (hα : 1 / 2 < α) (hβ : 0 < β)
    (hR : 0 < R) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ (2 * α - 1) * (∫ t in ρ..R, t ^ (2 * β - 2 * α)))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_weighted_intervalIntegral_rpow (by linarith [hα]) (by linarith [hβ]) hR

/-- Spherical area times a squared gradient power has net power `2β`. -/
theorem tendsto_vertexSpherePowerFlux {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * (ρ ^ (β - 1)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_rpow_right_zero (show 0 < 2 * β by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ρ hρ
  symm
  have hρ' : 0 < ρ := hρ
  rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul_natCast hρ'.le, ← Real.rpow_add hρ']
  congr 1
  push_cast
  ring

/-- A flux controlled by the wedge gradient bound and cylinder area vanishes
as the radius of the edge tube tends to zero. -/
theorem tendsto_edgeTubeFlux_of_eventually_abs_le {α β R C : ℝ} (hα : 1 / 2 < α)
    (hβ : 0 < β) (hR : 0 < R) {flux : ℝ → ℝ}
    (hflux : ∀ᶠ ρ : ℝ in 𝓝[>] 0, |flux ρ| ≤
      C * (ρ ^ (2 * α - 1) * (∫ t in ρ..R, t ^ (2 * β - 2 * α)))) :
    Tendsto flux (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hflux)
  simpa only [mul_zero] using (tendsto_edgeTubePowerFlux hα hβ hR).const_mul C

/-- A flux controlled by the vertex gradient bound and sphere area vanishes
as the sphere radius tends to zero. -/
theorem tendsto_vertexSphereFlux_of_eventually_abs_le {β C : ℝ} (hβ : 0 < β)
    {flux : ℝ → ℝ}
    (hflux : ∀ᶠ ρ : ℝ in 𝓝[>] 0, |flux ρ| ≤ C * (ρ ^ 2 * (ρ ^ (β - 1)) ^ 2)) :
    Tendsto flux (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hflux)
  simpa only [mul_zero] using (tendsto_vertexSpherePowerFlux hβ).const_mul C

#print axioms tendsto_edgeTubePowerFlux
#print axioms tendsto_vertexSpherePowerFlux
#print axioms tendsto_edgeTubeFlux_of_eventually_abs_le
#print axioms tendsto_vertexSphereFlux_of_eventually_abs_le

end ABG4.Rellich
