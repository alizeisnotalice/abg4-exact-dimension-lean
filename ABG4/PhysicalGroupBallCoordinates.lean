module

public import ABG4.PhysicalGroupFlatBall
public import Harmonic.AffineFaceFlux

@[expose] public section
namespace ABG4.PhysicalGroupBallCoordinates
open Set Metric Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout PhysicalMixedPreGroup
  RoundedGenerator SixFaces PhysicalGroupFlatBall
open scoped InnerProductSpace RealInnerProductSpace

theorem chart_dist_center (Q : OctadicPlacement) (x : Ambient 3) :
    dist (Q.chart x) Q.center = octadicScale Q.exponent*dist x 0 := by
  have hCenter : Q.place 0 = Q.center := by simp [OctadicPlacement.place]
  rw [← hCenter]
  exact Q.dist_place x 0

theorem chart_inner_normal (Q : OctadicPlacement) (x : Ambient 3) :
    ⟪Q.chart x-Q.center,affineFaceNormal Q.frame⟫_ℝ =
      octadicScale Q.exponent*x.ofLp (2 : Fin 3) := by
  change ⟪Q.center+octadicScale Q.exponent • Q.frame x-Q.center,affineFaceNormal Q.frame⟫_ℝ = _
  rw [add_comm Q.center,add_sub_cancel_right,real_inner_smul_left,affineFaceNormal,
    Q.frame.inner_map_map]
  congr 1
  change ⟪x,(EuclideanSpace.basisFun (Fin 3) ℝ) (Fin.last 2)⟫_ℝ = _
  rw [real_inner_comm,EuclideanSpace.basisFun_inner]
  rfl

/-- Transport the normalized half-ball statement to the actual oriented
physical scale and center used by the Brownian flux law. -/
theorem physical_halfBall_of_chart (Q : OctadicPlacement) {D : Set (Ambient 3)} {R : ℝ}
    (h : Q.chart ⁻¹' D ∩ ball (0 : Ambient 3) R = upperHalfSpace 2 ∩ ball (0 : Ambient 3) R) :
    ∀ z ∈ ball Q.center (R*octadicScale Q.exponent),
      z ∈ D ↔ 0 < ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ := by
  intro z hz
  let x := Q.chart.symm z
  have hX : Q.chart x = z := Q.chart.apply_symm_apply _
  rw [← hX] at hz ⊢
  have hB : x ∈ ball (0 : Ambient 3) R := by
    rw [mem_ball,chart_dist_center,mul_comm R,
      mul_lt_mul_iff_right₀ (octadicScale_pos _)] at hz
    exact mem_ball.mpr hz
  rw [chart_inner_normal,mul_pos_iff_of_pos_left (octadicScale_pos _)]
  exact
    ⟨fun hD => (show x ∈ upperHalfSpace 2 ∩ ball (0 : Ambient 3) R from h ▸ ⟨hD,hB⟩).1,
      fun hU => (show x ∈ Q.chart ⁻¹' D ∩ ball (0 : Ambient 3) R from h.symm ▸ ⟨hU,hB⟩).1⟩

/-- In physical coordinates, the actual pre-group Green potential has
a flat boundary chart of radius 12t/5 at each site. -/
theorem actual_preGroup_physical_halfBall {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let Q := ((tree tapered p).site n).placement
    ∀ z ∈ ball Q.center ((12/5:ℝ)*octadicScale Q.exponent),
      z ∈ preGroupFluid B p k ↔ 0 < ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ :=
  physical_halfBall_of_chart _ (actual_preGroup_comparison_ball B p hn)

/-- In physical coordinates, the actual serial old Green potential has
a flat boundary chart of radius 37t/50 at each site. -/
theorem actual_serial_old_physical_halfBall {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let T := tree tapered p
    let Q := (T.site n).placement
    ∀ z ∈ ball Q.center ((37/50:ℝ)*octadicScale Q.exponent),
      z ∈ fluidStage p (positiveProfile B) T.site n ↔ 0 < ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ :=
  physical_halfBall_of_chart _ (actual_serial_old_comparison_ball B p n)

end ABG4.PhysicalGroupBallCoordinates
