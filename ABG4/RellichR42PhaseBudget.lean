module

public import ABG4.RellichR42TraceGlue

@[expose] public section

namespace ABG4.Rellich

open ABG4.FacetSlopes ABG4.Periodic ABG4.PeriodicPropagation ABG4.RoundedGenerator
open ABG4.TaperedGenerator Harmonic Set

noncomputable section

private theorem roundedRise_pair_le {f : Ambient 2 → ℝ} {a b : ℝ}
    (hSlope : ∀ x y, |f x-f y| ≤ dist x y)
    (hRise : ∀ x, (f x-f 0)*tau = a*x.ofLp 0+b*x.ofLp 1) :
    a^2+b^2 ≤ tau^2 := by
  let v : Ambient 2 := WithLp.toLp 2 ![a,b]
  have hNorm : ‖v‖^2 = a^2+b^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hf := hSlope v 0
  rw [dist_zero_right] at hf
  have hr := hRise v
  change (f v-f 0)*tau = a*a+b*b at hr
  have hAbs := congrArg abs hr
  rw [abs_mul, abs_of_pos tau_positive,
    abs_of_nonneg (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))] at hAbs
  have hh := mul_le_mul_of_nonneg_right hf tau_positive.le
  by_contra! hBad
  have hBig : tau < ‖v‖ := by
    have h := hBad
    rw [← hNorm] at h
    exact (sq_lt_sq₀ tau_positive.le (norm_nonneg _)).mp h
  have hProd := mul_pos (sub_pos.mpr hBig) (tau_positive.trans hBig)
  nlinarith only [hProd, hh, hAbs, hNorm]

/-- The exact directed rise inequalities needed at rounded seams follow
from the periodic boundary root, slope, and vertical jet bounds. -/
theorem r42_roundedRiseBudget_of_phase_jet {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hRatio : ∀ p, (phaseU p (T p)-phaseV p (T p)/2)^2+
      (3/4:ℝ)*phaseV p (T p)^2 ≤ ((79/100:ℝ)*vertical p (T p))^2) :
    let d := taper_data_of_boundary hT hTper hRange hRoot hVertical
    RoundedRiseBudget (roundedNodeHeight (taperRoot d)) := by
  let d := taper_data_of_boundary hT hTper hRange hRoot hVertical
  let h := roundedNodeHeight (taperRoot d)
  have hS (i : TriangleIndex) (x y : Ambient 2) :
      |triangleHeight h i x-triangleHeight h i y| ≤ dist x y :=
    (r42_rounded_triangle_slope_from_phase_jet hT hTper hRange hRoot hVertical hRatio i x y).trans
      (mul_le_of_le_one_left dist_nonneg (by norm_num))
  constructor
  · intro i j
    exact roundedRise_pair_le (hS (i,j,true)) (fun x ↦ by
      simpa only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] using triangleHeight_lower_sub h i j x 0)
  · intro i j
    exact roundedRise_pair_le (hS (i,j,false)) (fun x ↦ by
      simpa only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] using triangleHeight_upper_sub h i j x 0)

#print axioms r42_roundedRiseBudget_of_phase_jet

end
end ABG4.Rellich
