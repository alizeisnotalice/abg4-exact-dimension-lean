module

public import ABG4.RellichRoundedSlope

/-!
# Affine slope bounds for the marked rounded triangles
-/

@[expose] public section

namespace ABG4.Rellich

open ABG4.PhysicalStage ABG4.RoundedGenerator Harmonic

/-- The rounded-rise bounds control the operator norm of every affine mark,
including the exterior and flat-ring cells. -/
theorem roundedProfile_affineSlope_le_one_of_rise_budget (F : Ambient 2 → ℝ)
    (hF : ∀ x, F x ≤ 0) (hS : TaperedSupport F) (h : RoundedRiseBudget (roundedNodeHeight F))
    (k : Fin (roundedProfile F hF hS).cellCount) :
    ‖((roundedProfile F hF hS).affineHeight k).linear.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let f := (roundedProfile F hF hS).affineHeight k
  change |f.linear x| ≤ 1 * ‖x‖
  have hf : f x - f 0 = f.linear x := by
    have hh := f.map_vadd 0 x
    change f (x + 0) = f.linear x + f 0 at hh
    rw [add_zero] at hh
    rw [hh,add_sub_cancel_right]
  rw [← hf,← dist_zero_right]
  change |profileAffineHeight (roundedNodeHeight F) (profileIndex.symm k) x -
    profileAffineHeight (roundedNodeHeight F) (profileIndex.symm k) 0| ≤ 1 * dist x 0
  rcases profileIndex.symm k with (⟨i,j,b⟩ | a) | a
  · cases b
    · simpa [profileAffineHeight] using
        triangleHeight_upper_slope (roundedNodeHeight F) i j (L := 1) (by norm_num)
          (by simpa only [one_mul] using h.upper i j) x 0
    · simpa [profileAffineHeight] using
        triangleHeight_lower_slope (roundedNodeHeight F) i j (L := 1) (by norm_num)
          (by simpa only [one_mul] using h.lower i j) x 0
  · simp [profileAffineHeight]
  · simp [profileAffineHeight]

/-- The actual R42 taper-to-rounded profile has the same bound on all its
marked affine normal slopes. -/
theorem taperedProfile_affineSlope_le_one_of_rise_budget {T : ABG4.Periodic.Phase → ℝ}
    (d : ABG4.TaperedGenerator.PeriodicGraphData T)
    (h : RoundedRiseBudget (roundedNodeHeight (ABG4.TaperedGenerator.taperRoot d)))
    (k : Fin (ABG4.TaperedGenerator.profile d).cellCount) :
    ‖((ABG4.TaperedGenerator.profile d).affineHeight k).linear.toContinuousLinearMap‖ ≤ 1 :=
  roundedProfile_affineSlope_le_one_of_rise_budget _ _ _ h k

#print axioms roundedProfile_affineSlope_le_one_of_rise_budget
#print axioms taperedProfile_affineSlope_le_one_of_rise_budget

end ABG4.Rellich
