module

public import ABG4.RellichWedgeVolumeChart
public import ABG4.RellichNearestSeam

/-!
# Longitudinal coordinates of nearest points on an edge
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped InnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a nearest point is in the relative interior of the edge, the query
point lies in the transverse midpoint plane through that point. -/
theorem wedgeVolumeChart_snd_eq_of_nearest_segment (e : WedgePoint ≃ᵃⁱ[ℝ] E)
    {S : Set E} {x c : E} {r : ℝ} (hr : 0 < r)
    (hNearest : ∀ y ∈ S, dist x c ≤ dist x y)
    (hSegment : ∀ t : ℝ, |t| < r →
      e (e.symm c + t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))) ∈ S) :
    ((wedgeVolumeChart e).symm x).2 = ((wedgeVolumeChart e).symm c).2 := by
  let Z : Set WedgePoint := e ⁻¹' S
  let X := e.symm x
  let C := e.symm c
  let v : WedgePoint := WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))
  have hnear : ∀ y ∈ Z, dist X C ≤ dist X y := by
    intro y hy
    rw [← e.dist_map X C, ← e.dist_map X y]
    simpa only [X,C,AffineIsometryEquiv.apply_symm_apply] using hNearest (e y) hy
  have hz := inner_sub_eq_zero_of_nearest_seam_segment hnear hr
    (v := v) (fun t ht ↦ hSegment t ht)
  simp only [WithLp.prod_inner_apply, v, inner_zero_right, Real.inner_apply, mul_one, zero_add] at hz
  exact sub_eq_zero.mp hz

/-- The longitudinal coordinate changes by at most the physical distance. -/
theorem wedgeVolumeChart_abs_snd_sub_le_dist (e : WedgePoint ≃ᵃⁱ[ℝ] E) (x y : E) :
    |((wedgeVolumeChart e).symm x).2 - ((wedgeVolumeChart e).symm y).2| ≤ dist x y := by
  let X := e.symm x
  let Y := e.symm y
  change |X.snd - Y.snd| ≤ dist x y
  rw [← e.symm.dist_map x y, dist_eq_norm]
  change |X.snd-Y.snd| ≤ ‖X-Y‖
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_snd,Real.norm_eq_abs,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A fixed longitudinal slice is null in the physical three-dimensional
volume of an isometric wedge chart. -/
theorem ae_wedgeVolumeChart_snd_ne [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : WedgePoint ≃ᵃⁱ[ℝ] E) (t : ℝ) :
    ∀ᵐ x : E, ((wedgeVolumeChart e).symm x).2 ≠ t := by
  let q := wedgeVolumeChart e
  let S := {x : E | (q.symm x).2 = t}
  have hSm : MeasurableSet S := (isClosed_eq (continuous_snd.comp q.symm.continuous)
    continuous_const).measurableSet
  have hQ : q ⁻¹' S = (univ : Set ℂ) ×ˢ {t} := by
    ext z
    change (q.symm (q z)).2 = t ↔ z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ ({t} : Set ℝ)
    simp
  have hp := (measurePreserving_wedgeVolumeChart e).measure_preimage hSm.nullMeasurableSet
  change (volume : Measure (ℂ × ℝ)) (q ⁻¹' S) = volume S at hp
  have hS : volume S = 0 := by
    rw [← hp,hQ,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]
  rw [ae_iff]
  simpa [S] using hS

#print axioms wedgeVolumeChart_snd_eq_of_nearest_segment
#print axioms wedgeVolumeChart_abs_snd_sub_le_dist
#print axioms ae_wedgeVolumeChart_snd_ne

end
end ABG4.Rellich
