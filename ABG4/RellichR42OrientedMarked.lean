module

public import ABG4.RellichR42OrientedBulk
public import ABG4.RellichR42MarkedCap

@[expose] public section

namespace ABG4.Periodic

open ABG4.ActualSerialSiteNearGeometry ABG4.ActualSerialSiteNormalization
open ABG4.MixedPhaseGeometry ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.Rellich ABG4.RoundedGenerator
open ABG4.SixFaces ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

/-- The literal R42 marked window has the full squared trace budget for
the normalized Brownian residual in every actual serial site, including
framed placements with oblique inward normals. -/
theorem r42_actual_oriented_serial_marked_trace {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let D := stage B 1 n
    let E := stage B 1 (n+1)
    let P := (r42TranslatedProfile (profile d)
      (rellichHorizontalPoint r42MarkedShift)).height ∘ rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let A := rellichTraceWindow P (3/5) r42MarkedPsi
    ∃ lam : ℝ, 0 < lam ∧
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (Q.center + s • r42ChartNormal Q))
        lam (Ici 0) 0 ∧
      let q := fun p ↦ cartGradSqWithin K
        (r42ChartResidual Q D E lam ∘ r42TranslatedCartesianChart r42MarkedShift) (p,P p)
      IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian P p * q p) A ∧
      (∫ p in A, rellichGraphJacobian P p * q p) ≤ (Certificate.sqrtRellich : ℝ)^2 ∧
      (∫ p in A, q p) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
  let Q := serialPlacement (taperRoot d) n
  let D := stage B 1 n
  let E := stage B 1 (n+1)
  obtain ⟨lam,hLam,hRight,hOld,hNew⟩ := r42_actual_serial_orientedSiteData B 1 n
  let t := octadicScale Q.exponent
  let u := r42ChartOldProfile Q D (t*lam)
  let U := r42ChartPotential Q E (t*lam)
  let V := r42ChartDomain Q E
  change R42FlatOldSiteData u at hOld
  change SiteHarmonicData V U at hNew
  have hGraph (y : Space) (hy : y ∈ ball 0 (469/1000:ℝ)) :
      y ∈ V ↔ (profile d).height (r42Horizontal y) < y 2 :=
    actual_serial_new_unit_domain d B n hy
  obtain ⟨G,hG,hGerm⟩ := hOld.comparison_extension
  have hF := hOld.centered_forcing_budget hNew.isOpen d hGraph hGerm
  have hComp := (r42_actual_serial_orientedComparison d B n hLam hRight).2
  have hW := r42_flat_bulk_energy_of_forcing hNew hOld d hT hRootSlope hRootVertical
    hGraph hG hGerm (fun y hy ↦ by
      have hyN : ‖y‖ ≤ 47/100 := by
        exact (show ‖y‖ < (469/1000:ℝ) from by
          simpa only [mem_ball, dist_zero_right] using hy.2).le.trans (by norm_num)
      have hz := (profile_height_depth d (r42Horizontal y)).1.trans ((hGraph y hy.2).mp hy.1).le
      exact hComp y hy.1 hyN hz) hF
  exact ⟨lam,hLam,hRight, r42_flat_site_rellich_trace_of_window_budgets hNew hOld hG hGerm hW hF
    d hT hRootSlope hRootVertical hRise hGraph r42MarkedShift (by norm_num) (by norm_num)
    r42MarkedPsi_contDiff (fun p _ ↦ r42MarkedPsi_top p) r42MarkedPsi_side_x r42MarkedPsi_side_y
    r42MarkedCap_area (fun _ hw ↦ r42MarkedCap_radius d hw) (fun w _ ↦ r42MarkedPsi_bounds w)
    (fun _ hw ↦ r42MarkedPsi_gradient hw.1.1)⟩

#print axioms r42_actual_oriented_serial_marked_trace

end

end ABG4.Periodic
