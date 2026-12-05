module

public import Harmonic.QuantitativeApertureFlux
public import ABG4.PhysicalLongShellGeometry
public import ABG4.PhysicalWindowCore
public import ABG4.PhysicalWordComparison

@[expose] public section

namespace ABG4.PhysicalLongLag

open Harmonic MeasureTheory Metric Set MixedPhaseGeometry PhysicalMixedLayout PhysicalStage SixFaces

noncomputable section

/-- Every actual mixed-root observation ball contained in a site aperture
admits the `r/16` lower charge from any near-central interior reference
point. The exterior test point is supplied by the limiting bilateral graph. -/
theorem actual_mixed_aperture_lower {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {z a : Ambient 3}
    (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {r : ℝ} (hr : 0 < r) (ha : dist a z ≤ r/4) {A : Set (Ambient 3)}
    (hBall : ball z r ⊆ A) (hFoot : A ⊆ openFootprintWindow) :
    r/16 * planarFluxPotential (horizontalRoot (mixedGraft B p)) a ≤
      (horizontalRootMeasure (mixedGraft B p)).real A := by
  let G := mixedGraft B p
  let D := horizontalRoot G
  have hTop := mixedGraft_topology B p
  have hD : IsOpen D := hTop.2.2.2.1
  have hG : G ⊆ horizontalPyramid := hTop.1
  have hUp : upperHalfSpace 2 ⊆ D := subset_union_left
  have hBelow := horizontalRoot_bounded_below hG
  have hCont := continuous_rootProfile_of_exteriorCorkscrews hG hD
    (actual_mixed_hasExteriorCorkscrews B p)
  have hSupp := outward_planarEntranceMeasure_frontier_compl hD hUp hBelow
  obtain ⟨M⟩ := actual_limiting_bilateral_graph B p hz hr
  obtain ⟨_,b,_,hb,_,hExterior⟩ := M.corkscrews_with_dist hD hz hr
  have hTest := planarEntranceMeasure_lower_at_corkscrews hD hUp hBelow hCont hSupp
    hr ha hb.le (hExterior.trans inter_subset_left)
  have hEq := horizontalRootMeasure_apply_eq_planarEntranceMeasure hG hD
    isOpen_ball.measurableSet (hBall.trans hFoot)
  change _ ≤ (horizontalRootMeasure G).real A
  apply hTest.trans
  rw [Measure.real, ← hEq]
  exact measureReal_mono (μ := horizontalRootMeasure G) hBall

/-- At every numbered physical installation the radius `t/40` ball is
centered within `t/100` of the old site center, lies in that same site's
full pyramid, and gives the lower charge `t/640` at any reference point
within a quarter of the observation radius. -/
theorem actual_mixed_site_aperture_lower {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let Q := ((tree tapered p).site n).placement
    let t := octadicScale Q.exponent
    let D := horizontalRoot (mixedGraft B p)
    let A := window tapered p n
    ∃ z ∈ frontier D, dist z Q.center ≤ t/100 ∧ ball z (t/40) ⊆ A ∧
      ∀ a : Ambient 3, dist a z ≤ (t/40)/4 →
        t/640 * planarFluxPotential D a ≤ (horizontalRootMeasure (mixedGraft B p)).real A := by
  dsimp only
  obtain ⟨z,hz,hc,hBall⟩ := mixed_site_frontier_core_with_center B p n
  refine ⟨z,hz,hc,hBall,?_⟩
  intro a ha
  have hWin : window tapered p n ⊆ openFootprintWindow :=
    ((facetIncidence B p).inside_root n).trans horizontalPyramid_subset_openFootprintWindow
  have hr : 0 < octadicScale (exponent tapered p n)/40 :=
    div_pos (octadicScale_pos _) (by norm_num)
  have h := actual_mixed_aperture_lower B p hz hr ha hBall hWin
  convert h using 2
  ring

end
end ABG4.PhysicalLongLag
