module

public import ABG4.RellichR42FarCapTrace

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich ABG4.TaperedGenerator
open Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Topology

noncomputable section

def r42FarCapCenter : Space := rellichCartesianPoint ((1/32,1/32),-(1/16))

def r42FarCapMultiplier : Phase × ℝ → ℝ :=
  r42FarRadialCutoff r42FarCapCenter (1/128) (3/128) ∘ rellichCartesianPoint

private theorem r42FarCap_chart_CLM_contDiff :
    ContDiff ℝ 2 (rellichCartesianPoint : Phase × ℝ → Space) :=
  contDiff_rellichCartesianPoint.of_le (by simp)

private theorem r42FarCap_side_clear (w : Phase × ℝ)
    (h : w.1.1 = 0 ∨ w.1.1 = 1/16 ∨ w.1.2 = 0 ∨ w.1.2 = 1/16 ∨ w.2 = 1/128) :
    r42FarCapMultiplier w = 0 := by
  apply r42FarRadialCutoff_eq_zero (by norm_num) (by norm_num)
  rw [dist_eq_norm]
  let x := rellichCartesianPoint w-r42FarCapCenter
  have hX (i : Fin 3) : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have h0 : x 0 = w.1.1-1/32 := rfl
  have h1 : x 1 = w.1.2-1/32 := rfl
  have h2 : x 2 = w.2+1/16 := by change w.2 - -(1/16:ℝ) = _; ring
  rcases h with h | h | h | h | h
  · have := hX 0; rw [h0,h] at this; norm_num at this; linarith
  · have := hX 0; rw [h0,h] at this; norm_num at this; linarith
  · have := hX 1; rw [h1,h] at this; norm_num at this; linarith
  · have := hX 1; rw [h1,h] at this; norm_num at this; linarith
  · have := hX 2; rw [h2,h] at this; norm_num at this; linarith

private theorem r42FarCap_area_bound : volume.real (rellichSquare (1/16)) ≤ 1 := by
  rw [rellichSquare, show Icc ((0, 0) : Phase) (1/16,1/16) = Icc (0:ℝ) (1/16) ×ˢ Icc (0:ℝ) (1/16) by
      ext p
      change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
      tauto,
    measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul]
  norm_num

theorem r42_far_cap_trace_window_contains {H : Phase → ℝ} {p : Phase}
    (hp : rellichCartesianPoint (p,H p) ∈ ball r42FarCapCenter (1/128)) :
    p ∈ rellichTraceWindow H (1/16) r42FarCapMultiplier := by
  refine ⟨r42FarRadialCutoff_eq_one (by norm_num) (by norm_num) (ball_subset_closedBall hp), ?_⟩
  have hR : ‖rellichCartesianPoint (p,H p)-r42FarCapCenter‖ < 1/128 := by rwa [← dist_eq_norm]
  have h0 := (PiLp.norm_apply_le (rellichCartesianPoint (p,H p)-r42FarCapCenter) 0).trans hR.le
  have h1 := (PiLp.norm_apply_le (rellichCartesianPoint (p,H p)-r42FarCapCenter) 1).trans hR.le
  change ‖p.1-1/32‖ ≤ (1:ℝ)/128 at h0
  change ‖p.2-1/32‖ ≤ (1:ℝ)/128 at h1
  rw [Real.norm_eq_abs, abs_le] at h0 h1
  exact ⟨⟨by linarith only [h0.1],by linarith only [h1.1]⟩,
    ⟨by linarith only [h0.2],by linarith only [h1.2]⟩⟩

/-- A fixed cutoff in the upscaled graph chart yields the numerical
cap estimate, with no analytic trace, forcing or energy input. -/
theorem r42_far_cap_local_square
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {D : Set Space} {U : Space → ℝ} {O : Set (Phase × ℝ)} {B : ℝ}
    (data : SiteHarmonicData D U) (hB : 0 ≤ B)
    (hValue : ∀ x ∈ closedBall r42FarCapCenter (1/16), U x ≤ B)
    (hO : IsOpen O)
    (hCap : rellichGraphCap (P.height ∘ rellichHorizontalPoint) (1/16) (1/128) ⊆ O)
    (hGraph : ∀ w ∈ O, rellichCartesianPoint w ∈ D ↔ P.height (rellichHorizontalPoint w.1) < w.2) :
    let H := P.height ∘ rellichHorizontalPoint
    let A := rellichTraceWindow H (1/16) r42FarCapMultiplier
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H (1/16) (1/128))
      (siteGraphCorrection U (fun _ ↦ 0)) (p,H p)
    IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) A ∧
      (∫ p in A, rellichGraphJacobian H p * q p) ≤ 2^20*B^2 := by
  let ζ := r42FarRadialCutoff r42FarCapCenter (1/128) (3/128)
  have hζ := r42FarRadialCutoff_contDiff r42FarCapCenter (1/128) (3/128)
  have hψ : ContDiff ℝ 1 r42FarCapMultiplier :=
    (hζ.comp r42FarCap_chart_CLM_contDiff).of_le (by norm_num)
  refine r42_far_cap_zero_trace P hLip hSlope φ hφ data r42FarCapCenter hB hValue
    hO hCap hGraph (by norm_num) (by norm_num) hψ (fun p _ ↦ r42FarCap_side_clear _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (fun y z ↦ ⟨r42FarCap_side_clear _ (Or.inr (Or.inl rfl)), r42FarCap_side_clear _ (Or.inl rfl)⟩)
    (fun x z ↦ ⟨r42FarCap_side_clear _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      r42FarCap_side_clear _ (Or.inr (Or.inr (Or.inl rfl)))⟩)
    (fun w _ ↦ smoothstep_bounds _) ?_ r42FarCap_area_bound ?_
  · intro w _
    change Real.sqrt (cartGradSq (ζ ∘ rellichCartesianPoint) w) ≤ _
    rw [cartGradSq_comp_cartesianPoint_eq_norm_gradient_at (hζ.differentiable (by norm_num) _),
      Real.sqrt_sq (norm_nonneg _)]
    exact (r42FarRadialCutoff_gradient _ (by norm_num) (by norm_num) _).trans (by norm_num)
  · intro w hw
    have hC : Continuous rellichCartesianPoint := r42FarCap_chart_CLM_contDiff.continuous
    have hSub : tsupport r42FarCapMultiplier ⊆ rellichCartesianPoint ⁻¹' tsupport ζ := by
      apply closure_minimal _ ((isClosed_tsupport ζ).preimage hC)
      exact fun x hx ↦ subset_tsupport _ hx
    exact r42FarRadialCutoff_tsupport _ (by norm_num) (by norm_num) (hSub hw.2)

#print axioms r42_far_cap_trace_window_contains
#print axioms r42_far_cap_local_square

end

end ABG4.Periodic
