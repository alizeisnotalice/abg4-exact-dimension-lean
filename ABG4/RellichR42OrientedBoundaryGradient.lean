module

public import ABG4.RellichR42OrientedSite

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage Filter Function Harmonic Set
open scoped Topology

noncomputable section

/-- The physical normal and an arbitrary unit chart direction both acquire
the marked rotation, and the width factor cancels against normalization. -/
theorem r42_chart_normalized_fderiv (Q : OctadicPlacement) {g : Space → ℝ}
    {y : Space} (hg : DifferentiableAt ℝ g (Q.chart y))
    {lam : ℝ} (hlam : 0 < lam) (v : Space) :
    fderiv ℝ (fun x ↦ g (Q.chart x) / (octadicScale Q.exponent * lam)) y v =
      fderiv ℝ g (Q.chart y) (Q.frame v) / lam := by
  have h := hg.comp y ((r42_chart_contDiff Q (k := 1)).differentiable (by norm_num) y)
  simp only [div_eq_inv_mul]
  have h' := (h.hasFDerivAt.const_mul (octadicScale Q.exponent * lam)⁻¹).fderiv
  simp only [Function.comp_apply] at h'
  rw [h']
  change (octadicScale Q.exponent * lam)⁻¹ * fderiv ℝ (g ∘ Q.chart) y v = _
  rw [r42_chart_fderiv Q hg]
  field_simp [(octadicScale_pos _).ne', hlam.ne']

/-- A local physical continuation certifies the one-sided derivative of
the actual zero-extended normalized potential in the marked chart. -/
theorem r42_chart_normalized_trace_fderiv (Q : OctadicPlacement) {D K : Set Space}
    {g : Space → ℝ} {y : Space} (hg : DifferentiableAt ℝ g (Q.chart y))
    (hy : y ∈ K) (hUnique : UniqueDiffWithinAt ℝ K y)
    (hAgree : ∀ x ∈ K, g (Q.chart x) = planarFluxPotential D (Q.chart x))
    {lam : ℝ} (hlam : 0 < lam) (v : Space) :
    fderivWithin ℝ (r42ChartPotential Q D (octadicScale Q.exponent*lam)) K y v =
      fderiv ℝ g (Q.chart y) (Q.frame v) / lam := by
  let G := fun x : Space ↦ g (Q.chart x) / (octadicScale Q.exponent * lam)
  have hDiff : DifferentiableAt ℝ G y := by
    have h : DifferentiableAt ℝ (g ∘ Q.chart) y :=
      hg.comp y ((r42_chart_contDiff Q (k := 1)).differentiable (by norm_num) y)
    dsimp only [G]
    simp only [div_eq_inv_mul]
    exact (h.hasFDerivAt.const_mul (octadicScale Q.exponent * lam)⁻¹).differentiableAt
  have hEq : EqOn G (r42ChartPotential Q D (octadicScale Q.exponent*lam)) K := by
    intro x hx
    change g (Q.chart x) / _ = planarFluxPotential D (Q.chart x) / _
    rw [hAgree x hx]
  rw [← fderivWithin_congr hEq (hEq hy), hDiff.fderivWithin hUnique]
  exact r42_chart_normalized_fderiv Q hg hlam v

#print axioms r42_chart_normalized_fderiv
#print axioms r42_chart_normalized_trace_fderiv

end

end ABG4.Periodic
