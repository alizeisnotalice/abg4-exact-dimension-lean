module

public import ABG4.MixedPhaseGeometry
public import ABG4.RellichPolyhedralSlope

@[expose] public section
namespace ABG4.MixedPhaseGeometry
open Set Harmonic PhysicalStage PhysicalMixedLayout RoundedGenerator SixFaces
open scoped NNReal

/-- The common slope of the glued cap comes from the already verified
rounded triangle slopes and the zero-height ring and exterior cells. -/
theorem profileSlope_of_generatorBounds {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    ProfileSlope B p := by
  let K : ℝ≥0 := ⟨(Certificate.slope:ℝ),by norm_num [Certificate.slope]⟩
  have hC : 0 ≤ (Certificate.slope:ℝ) := K.property
  have hp : LipschitzWith K (positiveProfile B).height := by
    apply CapProfile.height_lipschitzWith_of_cells
    intro i
    let a := profileIndex.symm i
    change LipschitzWith K (profileAffineHeight (roundedNodeHeight t) a)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    change |profileAffineHeight (roundedNodeHeight t) a x -
      profileAffineHeight (roundedNodeHeight t) a y| ≤ (Certificate.slope:ℝ)*dist x y
    rcases a with (a | a) | a
    · exact B.centralSlope a x y
    · change |(0:ℝ)-0| ≤ _
      simpa only [sub_self,abs_zero] using mul_nonneg hC (dist_nonneg (x := x) (y := y))
    · change |(0:ℝ)-0| ≤ _
      simpa only [sub_self,abs_zero] using mul_nonneg hC (dist_nonneg (x := x) (y := y))
  intro n x y
  classical
  by_cases h : highLabel p n
  · rw [profileAt,ite_eq_left h]
    have h' := hp.dist_le_mul x y
    rw [Real.dist_eq] at h'
    exact h'
  · rw [profileAt,ite_eq_right h,CapProfile.flat_height,CapProfile.flat_height,sub_self,abs_zero]
    exact mul_nonneg hC dist_nonneg

theorem actual_finite_bilateral_graph {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (m : ℕ) {z : Ambient 3} (hz : z ∈ frontier (stage B p m))
    {r : ℝ} (hr : 0 < r) : Nonempty (BilateralGraphModel (stage B p m) z r) :=
  finite_stage_bilateral_graph B p (profileSlope_of_generatorBounds B p) m hz hr

theorem actual_limiting_bilateral_graph {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p)))
    {r : ℝ} (hr : 0 < r) : Nonempty (BilateralGraphModel (horizontalRoot (mixedGraft B p)) z r) :=
  limiting_bilateral_graph B p (profileSlope_of_generatorBounds B p) hz hr

theorem actual_limiting_corkscrews {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    {z : Ambient 3} (hz : z ∈ frontier (horizontalRoot (mixedGraft B p))) {r : ℝ} (hr : 0 < r) :
    ∃ x y, Metric.ball x (r/8) ⊆ horizontalRoot (mixedGraft B p) ∩ Metric.ball z r ∧
      Metric.ball y (r/8) ⊆ (closure (horizontalRoot (mixedGraft B p)))ᶜ ∩ Metric.ball z r := by
  obtain ⟨M⟩ := actual_limiting_bilateral_graph B p hz hr
  exact M.corkscrews (mixedGraft_topology B p).2.2.2.1 hz hr

#print axioms profileSlope_of_generatorBounds
#print axioms actual_finite_bilateral_graph
#print axioms actual_limiting_bilateral_graph
#print axioms actual_limiting_corkscrews

end ABG4.MixedPhaseGeometry
