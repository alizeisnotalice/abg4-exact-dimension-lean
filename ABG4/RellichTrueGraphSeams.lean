module

public import ABG4.RellichPhysicalAffineSeams
public import Harmonic.PlanarFluxGeometry

/-!
# Physical seams restricted to the actual cap graph

The union of lifted coincidence lines is useful for detecting affine charts.
Restricting the lines to the actual graph keeps every seam point on the
boundary, where a correction with homogeneous graph trace vanishes.
-/

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich Filter Harmonic MeasureTheory Set

/-- The part of the lifted physical seam family on the actual cap graph. -/
noncomputable def capProfileTrueGraphSeams (P : CapProfile) : Set Space :=
  {z | planarHeight z = P.height (dropLast z)} ∩ ⋃ s, (capProfilePhysicalSeam P s).carrier

theorem isClosed_capProfileTrueGraphSeams (P : CapProfile) :
    IsClosed (capProfileTrueGraphSeams P) := by
  apply (isClosed_eq continuous_planarHeight (P.continuous_height.comp (continuous_dropLast 2))).inter
  apply isClosed_iUnion_of_finite
  intro s
  change IsClosed ((fun z : Space ↦ z - (capProfilePhysicalSeam P s).base) ⁻¹'
    ((capProfilePhysicalSeam P s).direction : Set Space))
  exact (capProfilePhysicalSeam P s).direction.isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)

theorem planarHeight_eq_of_mem_capProfileTrueGraphSeams (P : CapProfile) {z : Space}
    (hz : z ∈ capProfileTrueGraphSeams P) : planarHeight z = P.height (dropLast z) := hz.1

/-- At any point of the cap graph, membership is unchanged by restricting
the physical seams to the graph. -/
theorem notMem_capProfileTrueGraphSeams_iff_of_height_eq (P : CapProfile) {z : Space}
    (hz : planarHeight z = P.height (dropLast z)) :
    z ∉ capProfileTrueGraphSeams P ↔ ∀ s, z ∉ (capProfilePhysicalSeam P s).carrier := by
  constructor
  · exact fun h s hs ↦ h ⟨hz, mem_iUnion.mpr ⟨s, hs⟩⟩
  · rintro h ⟨_, hm⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hm
    exact h s hs

private theorem dropLast_rellichCartesianPoint_trueSeams (w : Phase × ℝ) :
    dropLast (rellichCartesianPoint w) = rellichHorizontalPoint w.1 := by
  rw [rellichHorizontalPoint_apply]
  ext i
  fin_cases i <;> rfl

private theorem planarHeight_rellichCartesianPoint_trueSeams (w : Phase × ℝ) :
    planarHeight (rellichCartesianPoint w) = w.2 := rfl

theorem snd_eq_height_of_rellichCartesianPoint_mem_capProfileTrueGraphSeams (P : CapProfile)
    {w : Phase × ℝ} (hw : rellichCartesianPoint w ∈ capProfileTrueGraphSeams P) :
    w.2 = P.height (rellichHorizontalPoint w.1) := by
  simpa only [planarHeight_rellichCartesianPoint_trueSeams, dropLast_rellichCartesianPoint_trueSeams]
    using planarHeight_eq_of_mem_capProfileTrueGraphSeams P hw

theorem graph_point_off_capProfileTrueGraphSeams_iff (P : CapProfile) (p : Phase) :
    (rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉ capProfileTrueGraphSeams P) ↔
      ∀ s, rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉
        (capProfilePhysicalSeam P s).carrier := by
  apply notMem_capProfileTrueGraphSeams_iff_of_height_eq
  rw [planarHeight_rellichCartesianPoint_trueSeams, dropLast_rellichCartesianPoint_trueSeams]

theorem ae_capProfile_graph_off_trueGraphSeams (P : CapProfile) (U : Set Phase) :
    ∀ᵐ p ∂volume.restrict U,
      rellichCartesianPoint (p, P.height (rellichHorizontalPoint p)) ∉ capProfileTrueGraphSeams P :=
  (ae_capProfile_graph_off_physicalSeams P U).mono fun p hp ↦
    (graph_point_off_capProfileTrueGraphSeams_iff P p).mpr hp

end ABG4.Periodic
