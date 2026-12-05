module

public import ABG4.RellichCenteredWedgeChart
public import ABG4.RellichScaledEdgeValue

/-!
# Scaled wedge cylinders fit inside a local physical graph chart
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Metric Set
open scoped ContDiff Laplacian Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict inequality in the cosine condition excludes the axis. -/
theorem wedgeAngularCondition_strict_iff {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (z : ℂ) : ‖z‖*Real.cos θ < z.re ↔ 0 < ‖z‖ ∧ |z.arg| < θ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn := norm_pos_iff.mpr hz
    have h := wedgeAngularCondition_iff hθ₀ hθπ z
    have he := wedgeCosineWall_iff hθ₀ hθπ hn
    constructor
    · intro hs
      exact ⟨hn,lt_of_le_of_ne (h.mp hs.le) (fun eq ↦ hs.ne (he.mpr eq))⟩
    · rintro ⟨_,hs⟩
      exact lt_of_le_of_ne (h.mpr hs.le) (fun eq ↦ hs.ne (he.mp eq))

omit [FiniteDimensional ℝ E] in
/-- The radius-`r` cylinder lies in the chart ball of radius greater than
`2r`. Its open interior and walls transfer to the fluid and complement
under the exact centered epigraph chart. -/
theorem wedgeCylinder_mapsTo_of_local_chart (e : WedgePoint ≃ᵃⁱ[ℝ] E)
    {c : E} {D : Set E} {r R θ : ℝ} (he : e 0 = c)
    (hr : 0 < r) (hR : 2*r < R) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 3*Real.pi/4)
    (hD : ∀ x, e x ∈ ball c R →
      (e x ∈ D ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < θ))
    (hWall : ∀ x, e x ∈ ball c R →
      ‖x.fst‖*Real.cos θ = x.fst.re → e x ∉ D) :
    MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderClosed θ 0) (ball c R) ∧
    MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderOpen θ 0) D ∧
    MapsTo (fun y : WedgePoint ↦ e (r • y))
      (wedgeCylinderClosed θ 0 ∩ {y | ‖y.fst‖ * Real.cos θ = y.fst.re}) Dᶜ := by
  have hK (y : WedgePoint) (hy : y ∈ wedgeCylinderClosed θ 0) :
      e (r • y) ∈ ball c R := by
    rw [← he,mem_ball,e.dist_map,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (norm_le_two_of_mem_centered_wedgeCylinder hy) hr.le).trans_lt
      (by simpa only [mul_comm] using hR)
  have normScale (y : WedgePoint) : ‖(r • y).fst‖ = r*‖y.fst‖ := by
    rw [WithLp.smul_fst,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have reScale (y : WedgePoint) : ((r • y).fst).re = r*y.fst.re := by
    rw [WithLp.smul_fst,Complex.real_smul,Complex.mul_re]
    simp
  have hθp : θ ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨fun y hy ↦ hK y hy,?_ ,?_⟩
  · intro y hy
    have hb := hK y (wedgeCylinderOpen_subset_closed θ 0 hy)
    apply (hD (r • y) hb).2
    apply (wedgeAngularCondition_strict_iff hθ₀ hθp _).1
    rw [normScale,reScale, mul_assoc]
    exact mul_lt_mul_of_pos_left hy.2.2 hr
  · intro y hy
    have hb := hK y hy.1
    apply hWall (r • y) hb
    rw [normScale,reScale,mul_assoc,hy.2]

#print axioms wedgeAngularCondition_strict_iff
#print axioms wedgeCylinder_mapsTo_of_local_chart

end
end ABG4.Rellich
