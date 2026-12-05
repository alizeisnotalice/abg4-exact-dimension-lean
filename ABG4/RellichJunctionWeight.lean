module

public import ABG4.RellichNearestAxis
public import ABG4.RellichQuantitativeSeamProfile
public import ABG4.RellichSeamTubeGeometry
public import ABG4.RellichWeightedTube

/-!
# A fixed longitudinal majorant for the junction-distance power
-/

@[expose] public section

namespace ABG4.Rellich

open Filter InnerProductSpace MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Periodic
open scoped Topology

noncomputable section

/-- Sum of the longitudinal powers centered at the projections of the
actual graph junctions onto a fixed physical axis. -/
def graphJunctionAxisWeight (P : CapProfile) (e : WedgePoint ≃ᵃⁱ[ℝ] Space) (s t : ℝ) : ℝ :=
  1 + ∑ p ∈ (finite_capProfileAffineJunctions P).toFinset,
    |t-((wedgeVolumeChart e).symm (horizontalLayer (P.height p) p)).2|^s

theorem graphJunctionAxisWeight_nonneg (P : CapProfile) (e : WedgePoint ≃ᵃⁱ[ℝ] Space)
    (s t : ℝ) : 0 ≤ graphJunctionAxisWeight P e s t := by
  unfold graphJunctionAxisWeight
  positivity

theorem integrableOn_graphJunctionAxisWeight (P : CapProfile) (e : WedgePoint ≃ᵃⁱ[ℝ] Space)
    {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntegrableOn (graphJunctionAxisWeight P e s) (Icc a b) := by
  have h₁ : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  exact h₁.add (integrable_finsetSum _ fun _ _ ↦ integrableOn_abs_sub_rpow_Icc hs)

/-- The capped junction-distance power at a true graph seam point is
bounded by the sum of fixed longitudinal endpoint powers at the matching
axial coordinate. -/
theorem junctionRadius_rpow_le_graphJunctionAxisWeight
    (P : CapProfile) (hLip : LipschitzWith 1 P.height) (e : WedgePoint ≃ᵃⁱ[ℝ] Space)
    {x c : Space} (hc : c ∈ capProfileTrueGraphSeams P)
    (hAx : ((wedgeVolumeChart e).symm x).2 = ((wedgeVolumeChart e).symm c).2)
    (hOff : ∀ p ∈ capProfileAffineJunctions P,
      ((wedgeVolumeChart e).symm x).2 ≠
        ((wedgeVolumeChart e).symm (horizontalLayer (P.height p) p)).2)
    {s : ℝ} (hs : s ≤ 0) :
    (lineJunctionRadius (capProfileAffineJunctions P) (dropLast c))^s ≤
      2^(-s) * graphJunctionAxisWeight P e s ((wedgeVolumeChart e).symm x).2 := by
  let J := capProfileAffineJunctions P
  let t := ((wedgeVolumeChart e).symm x).2
  let M := (finite_capProfileAffineJunctions P).toFinset
  let tJ (p : Ambient 2) := ((wedgeVolumeChart e).symm (horizontalLayer (P.height p) p)).2
  let g := graphJunctionAxisWeight P e s t
  have hSum₀ : 0 ≤ (∑ p ∈ M, |t-tJ p|^s) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg : 1 ≤ g := le_add_of_nonneg_right hSum₀
  have hConst : 1 ≤ (2:ℝ)^(-s) := Real.one_le_rpow (by norm_num) (neg_nonneg.mpr hs)
  have hOne : (1 : ℝ) ≤ (2:ℝ)^(-s) * g :=
    le_mul_of_one_le_left (zero_le_one.trans hg) hConst |>.trans' hg
  by_cases hJ : J.Nonempty
  · obtain ⟨p,hp,hpc,_⟩ := exists_nearest_seam_point (finite_capProfileAffineJunctions P).isClosed hJ
      (dropLast c)
    have hRad : lineJunctionRadius J (dropLast c) = min 1 (dist (dropLast c) p) := by
      rw [lineJunctionRadius,ite_eq_left hJ]
      exact congrArg (min 1) hpc.symm
    change (lineJunctionRadius J (dropLast c))^s ≤ (2:ℝ)^(-s)*g
    rw [hRad]
    by_cases hcase : 1 ≤ dist (dropLast c) p
    · rw [min_eq_left hcase,Real.one_rpow]
      exact hOne
    · have hd : 0 < |t-tJ p| := abs_pos.mpr (sub_ne_zero.mpr (hOff p hp))
      have hj : planarHeight (n := 2) (horizontalLayer (P.height p) p) =
          P.height (dropLast (horizontalLayer (P.height p) p)) := by
        simp only [planarHeight,horizontalLayer_height,dropLast_horizontalLayer]
      have hD := dist_le_two_horizontal_of_on_capProfile_graph P hLip
        (planarHeight_eq_of_mem_capProfileTrueGraphSeams P hc) hj
      rw [dropLast_horizontalLayer] at hD
      have hAxial := wedgeVolumeChart_abs_snd_sub_le_dist e c (horizontalLayer (P.height p) p)
      have htd : |t-tJ p| ≤ 2 * dist (dropLast c) p := by
        simpa only [t,tJ,hAx] using hAxial.trans hD
      have hb : |t-tJ p| / 2 ≤ dist (dropLast c) p := by linarith
      have hPow := Real.rpow_le_rpow_of_nonpos (half_pos hd) hb hs
      rw [min_eq_right (le_of_not_ge hcase)]
      refine hPow.trans_eq (Real.div_rpow (abs_nonneg _) (by norm_num) _) |>.trans ?_
      rw [div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
      have hSum : |t-tJ p|^s ≤ ∑ q ∈ M, |t-tJ q|^s :=
        Finset.single_le_sum (f := fun q ↦ |t-tJ q|^s)
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          ((finite_capProfileAffineJunctions P).mem_toFinset.mpr hp)
      exact mul_le_mul_of_nonneg_left (hSum.trans (by dsimp [g,graphJunctionAxisWeight,M,tJ]; linarith))
        (Real.rpow_nonneg (by norm_num) _)
  · change (lineJunctionRadius J (dropLast c))^s ≤ (2:ℝ)^(-s)*g
    rw [lineJunctionRadius,ite_eq_right hJ,Real.one_rpow]
    exact hOne

/-- All projected junction slices can be removed simultaneously in a
fixed wedge chart with no loss of physical volume. -/
theorem ae_off_graphJunctionAxis_slices (P : CapProfile) (e : WedgePoint ≃ᵃⁱ[ℝ] Space) :
    ∀ᵐ x : Space, ∀ p ∈ capProfileAffineJunctions P,
      ((wedgeVolumeChart e).symm x).2 ≠
        ((wedgeVolumeChart e).symm (horizontalLayer (P.height p) p)).2 := by
  classical
  let J := (finite_capProfileAffineJunctions P).toFinset
  have h : ∀ᵐ x : Space, ∀ p : J,
      ((wedgeVolumeChart e).symm x).2 ≠
        ((wedgeVolumeChart e).symm (horizontalLayer (P.height p) p)).2 :=
    ae_all_iff.mpr fun p ↦ ae_wedgeVolumeChart_snd_ne e _
  exact h.mono fun x hx p hp ↦ hx ⟨p,(finite_capProfileAffineJunctions P).mem_toFinset.mpr hp⟩

#print axioms integrableOn_graphJunctionAxisWeight
#print axioms junctionRadius_rpow_le_graphJunctionAxisWeight
#print axioms ae_off_graphJunctionAxis_slices

end
end ABG4.Rellich
