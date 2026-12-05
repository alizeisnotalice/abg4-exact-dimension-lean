module

public import ABG4.RellichLineSeparation

/-!
# Quantitative scale for the two affine graph faces near a seam
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Metric Set Harmonic
open ABG4.PhysicalStage
open scoped Topology

/-- The local two-face description is available on a disk of radius
proportional to the capped distance to the finite junction set. -/
theorem capProfile_uniform_min_or_max_on_seam_disk (P : CapProfile) :
    ∃ c > 0, ∀ i j, P.affineHeight i ≠ P.affineHeight j →
      ∀ x ∈ capProfileCoincidence P i j, x ∉ capProfileAffineJunctions P →
      let r := c * lineJunctionRadius (capProfileAffineJunctions P) x
      0 < r ∧ ∃ a b : Fin P.cellCount,
        P.affineHeight a x = P.height x ∧ P.affineHeight b x = P.height x ∧
        EqOn P.height (P.affineHeight a)
          (ball x r ∩ {y | P.affineHeight j y ≤ P.affineHeight i y}) ∧
        EqOn P.height (P.affineHeight b)
          (ball x r ∩ {y | P.affineHeight i y ≤ P.affineHeight j y}) ∧
        (EqOn P.height (fun y ↦ min (P.affineHeight a y) (P.affineHeight b y)) (ball x r) ∨
          EqOn P.height (fun y ↦ max (P.affineHeight a y) (P.affineHeight b y)) (ball x r)) := by
  obtain ⟨c,hc,hDisk⟩ := capProfile_exists_uniform_closedBall_avoids_distinct_coincidences P
  refine ⟨c,hc,?_⟩
  intro i j hij x hx hjun r
  have hDisk' := hDisk i j hij x hx hjun
  have hr : 0 < r := hDisk'.1
  let A := P.affineHeight i - P.affineHeight j
  have hEq := (mem_capProfileCoincidence P i j x).mp hx
  have hAx : A x = 0 := sub_eq_zero.mpr hEq
  have hA : A.linear ≠ 0 := by
    intro hn
    apply hij
    ext y
    have ht := A.map_vadd x (y-x)
    change A (y-x+x) = A.linear (y-x) + A x at ht
    rw [sub_add_cancel,hn,LinearMap.zero_apply,hAx,add_zero] at ht
    exact sub_eq_zero.mp ht
  have hSep (y : Ambient 2) (hy : y ∈ ball x r) (hyA : A y ≠ 0)
      (a b : Fin P.cellCount) (hab : P.affineHeight a y = P.affineHeight b y) :
      P.affineHeight a = P.affineHeight b := by
    by_contra hne
    have hymem := (mem_capProfileCoincidence P a b y).mpr hab
    by_cases hs : capProfileCoincidence P a b = capProfileCoincidence P i j
    · exact hyA (sub_eq_zero.mpr ((mem_capProfileCoincidence P i j y).mp (hs ▸ hymem)))
    · exact Set.disjoint_left.mp (hDisk'.2 a b hne (Ne.symm hs)) (ball_subset_closedBall hy) hymem
  have hSelect (y : Ambient 2) (_ : y ∈ ball x r) : ∃ a, P.height y = P.affineHeight a y := by
    obtain ⟨a,ha⟩ := P.exists_cell y
    exact ⟨a,P.height_eq ha⟩
  obtain ⟨a,b,ha,hb,hM⟩ := exists_two_affine_on_ball_of_seam P.affineHeight
    P.continuous_height hr A hA hAx hSelect hSep
  refine ⟨hr,a,b,(ha ⟨mem_ball_self hr,hAx.ge⟩).symm,
    (hb ⟨mem_ball_self hr,hAx.le⟩).symm,?_ ,?_,hM⟩
  · exact fun y hy ↦ ha ⟨hy.1,sub_nonneg.mpr hy.2⟩
  · exact fun y hy ↦ hb ⟨hy.1,sub_nonpos.mpr hy.2⟩

#print axioms capProfile_uniform_min_or_max_on_seam_disk

end ABG4.Rellich
