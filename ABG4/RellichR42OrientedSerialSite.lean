module

public import ABG4.RellichR42OrientedSite
public import ABG4.RellichR42FarFinite
public import ABG4.PhysicalGroupFlatBall

@[expose] public section

namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.PhysicalGroupFlatBall ABG4.PhysicalMixedLayout
open ABG4.PhysicalStage ABG4.Rellich ABG4.RoundedGenerator ABG4.SixFaces
open Harmonic Metric Set

noncomputable section

/-- The two consecutive physical stages have the actual local harmonic data
in the installed site's marked chart. The old center is normalized by its
strictly positive physical inward derivative. -/
theorem r42_actual_serial_orientedSiteData {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let Q := ((tree tapered p).site n).placement
    let D := stage B p n
    let E := stage B p (n+1)
    let t := octadicScale Q.exponent
    ∃ lam : ℝ, 0 < lam ∧
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (Q.center + s • r42ChartNormal Q))
        lam (Ici 0) 0 ∧
      R42FlatOldSiteData (r42ChartOldProfile Q D (t * lam)) ∧
      SiteHarmonicData (r42ChartDomain Q E) (r42ChartPotential Q E (t * lam)) := by
  let Q := ((tree tapered p).site n).placement
  let D := stage B p n
  let E := stage B p (n+1)
  obtain ⟨hD,hDConn,hDUpper,hDLower,hDCont,_⟩ := r42_finite_stage_geometry B p n
  obtain ⟨hE,hEConn,hEUpper,hELower,hECont,_⟩ := r42_finite_stage_geometry B p (n+1)
  have hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100) := by
    rw [show (74/100 : ℝ) = 37/50 by norm_num]
    exact actual_serial_old_comparison_closedBall B p n
  obtain ⟨lam,hLam,hRight⟩ := r42_chart_inwardDerivative_exists Q
    hD hDConn hDUpper hDLower hDCont hFlat
  exact ⟨lam,hLam,hRight, r42_chartOldProfile_data Q hD hDUpper hDLower hDCont hFlat hLam hRight,
    r42_chartPotential_data Q hE hEConn hEUpper hELower hECont
      (mul_pos (octadicScale_pos _) hLam)⟩

#print axioms r42_actual_serial_orientedSiteData

end

end ABG4.Periodic
