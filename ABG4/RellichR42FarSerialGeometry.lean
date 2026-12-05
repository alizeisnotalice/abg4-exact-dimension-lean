module

public import ABG4.RellichR42OrientedSite
public import ABG4.RellichR42FarFinite

@[expose] public section
namespace ABG4.Periodic

open ABG4.MixedPhaseGeometry ABG4.PhysicalMixedLayout ABG4.PhysicalStage
open ABG4.ReflectedKernel ABG4.RoundedGenerator ABG4.SixFaces
open Filter Harmonic Metric Set
open scoped Topology

noncomputable section

private theorem r42_serial_height_outer {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (j : ℕ) (x : Ambient 2)
    (hx : x 0 ≤ -(Certificate.c:ℝ) ∨ (Certificate.c:ℝ) ≤ x 0 ∨
          x 1 ≤ -(Certificate.c:ℝ) ∨ (Certificate.c:ℝ) ≤ x 1) :
    (profileAt p (positiveProfile B) j).height x = 0 := by
  classical
  by_cases h : highLabel p j
  · rw [profileAt,ite_eq_left h]
    exact roundedProfile_height_outer _ B.nonpos B.support _ hx
  · rw [profileAt,ite_eq_right h,CapProfile.flat_height]

private theorem r42_serial_profile_depth {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (j : ℕ) (x : Ambient 2) :
    -(2*(Certificate.eps:ℝ)) ≤ (profileAt p (positiveProfile B) j).height x := by
  classical
  by_cases h : highLabel p j
  · by_cases hx : x 0 ∈ Icc (-(Certificate.c:ℝ)) (Certificate.c:ℝ) ∧
        x 1 ∈ Icc (-(Certificate.c:ℝ)) (Certificate.c:ℝ)
    · obtain ⟨i,hi⟩ := exists_triangleCell x hx.1 hx.2
      rw [profileAt,ite_eq_left h,positiveProfile,roundedProfile_height_triangle _ _ _ hi]
      exact (abs_le.mp (OrientedFacetWindows.rounded_central_depth v B.depth B.nonpos i x hi)).1
    · push Not at hx
      rw [r42_serial_height_outer B p j x (by
        by_contra hn
        push Not at hn
        exact hx ⟨hn.1.le,hn.2.1.le⟩ ⟨hn.2.2.1.le,hn.2.2.2.le⟩)]
      norm_num [Certificate.eps]
  · rw [profileAt,ite_eq_right h,CapProfile.flat_height]
    norm_num [Certificate.eps]

private theorem r42_pyramid_subset_ball_one : horizontalPyramid ⊆ ball (0:Space) 1 := by
  intro x hx
  have h₀ := hx (0:Fin 2)
  have h₁ := hx (1:Fin 2)
  change |x 2| < (1/5:ℝ)*(1/2-|x 0|) at h₀
  change |x 2| < (1/5:ℝ)*(1/2-|x 1|) at h₁
  have hCoord (j : Fin 3) : |x j| ≤ 1/2 := by
    fin_cases j
    · change |x 0| ≤ 1/2
      linarith only [h₀, abs_nonneg (x 2)]
    · change |x 1| ≤ 1/2
      linarith only [h₁, abs_nonneg (x 2)]
    · change |x 2| ≤ 1/2
      linarith only [h₀, abs_nonneg (x 0)]
  rw [mem_ball,dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have hSq (j : Fin 3) : (x j)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord j) 2
  nlinarith only [hSq 0,hSq 1,hSq 2]

/-- Trace radius and graft depth in the actual marked serial chart.
The whole added fluid is bounded and the old stage is nested. -/
theorem r42_serial_graft_geometry {v : Ambient 2 → ℝ} (B : GeneratorBounds v)
    (p : ℝ) (n : ℕ) :
    let s := (tree v p).site n
    let Q := s.placement
    let D := stage B p n
    let E := stage B p (n+1)
    D ⊆ E ∧ Bornology.IsBounded (E \ D) ∧
      (∀ y ∈ frontier D ∩ E,
        ‖y-Q.center‖ ≤ (355/1000:ℝ)*octadicScale Q.exponent ∧
        plateHeight (r42ChartNormal Q) (y-Q.center) = 0) ∧
      ∀ (hOld : ∀ y, ‖y-Q.center‖ ≤ (74/100:ℝ)*octadicScale Q.exponent →
            (y ∈ D ↔ 0 < plateHeight (r42ChartNormal Q) (y-Q.center)))
        y, y ∈ E → ‖y-Q.center‖ ≤ (39/100:ℝ)*octadicScale Q.exponent →
        -(2*(Certificate.eps:ℝ)*octadicScale Q.exponent) < plateHeight (r42ChartNormal Q) (y-Q.center) := by
  let s := (tree v p).site n
  let Q := s.placement
  let D := stage B p n
  let E := stage B p (n+1)
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  have hD : IsOpen D := fluidStage_open _ _ _ _
  have hGrow : E = D ∪ siteCap p (positiveProfile B) s := fluidStage_succ _ _ _ _
  have hChart (z : Space) (hz : z ∈ horizontalPyramid) : Q.chart z ∈ D ↔ 0 < z 2 := by
    have hwin : Q.chart z ∈ siteWindow s := ⟨z,hz,rfl⟩
    have hEq := actual_stage_flat B p n
    change D ∩ siteWindow s = siteOldFluid s at hEq
    constructor
    · intro h
      obtain ⟨x,hx,hxz⟩ := show Q.chart z ∈ siteOldFluid s from hEq ▸ ⟨h,hwin⟩
      exact Q.chart.injective hxz ▸ hx.2
    · intro h
      have hh : Q.chart z ∈ siteOldFluid s := ⟨z,⟨hz,h⟩,rfl⟩
      exact (show Q.chart z ∈ D ∩ siteWindow s from hEq.symm ▸ hh).1
  have hDE : D ⊆ E := by rw [hGrow]; exact subset_union_left
  refine ⟨hDE, ?_, ?_, ?_⟩
  · have hSub : E \ D ⊆ Q.chart '' closedBall 0 1 := by
      rintro y ⟨hy,hyD⟩
      rcases (show y ∈ D ∪ siteCap p (positiveProfile B) s from hGrow ▸ hy) with h | ⟨z,hz,rfl⟩
      · exact (hyD h).elim
      · exact ⟨z,ball_subset_closedBall (r42_pyramid_subset_ball_one hz.1),rfl⟩
    exact ((isCompact_closedBall (0:Space) 1).image Q.chart.continuous).isBounded.subset hSub
  · rintro y ⟨hy,hyE⟩
    have hyD : y ∉ D := fun h ↦ hy.2 (hD.interior_eq.symm ▸ h)
    rcases (show y ∈ D ∪ siteCap p (positiveProfile B) s from hGrow ▸ hyE) with hh | ⟨z,hz,rfl⟩
    · exact (hyD hh).elim
    have hzTop : z 2 ≤ 0 := le_of_not_gt (fun h ↦ hyD ((hChart z hz.1).2 h))
    have hzBottom : 0 ≤ z 2 := by
      let A := Q.chart ⁻¹' D
      have hzF : z ∈ frontier A := by change z ∈ frontier (Q.chart ⁻¹' D); rwa [← Q.chart.preimage_frontier]
      have hzF' : z ∈ frontier (A ∩ horizontalPyramid) ∩ horizontalPyramid := by
        rw [frontier_inter_open_inter isOpen_horizontalPyramid]
        exact ⟨hzF,hz.1⟩
      exact closure_minimal (s := A ∩ horizontalPyramid)
        (fun x hx ↦ ((hChart x hx.2).1 hx.1).le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
        hzF'.1.1
    have hzZ : z 2 = 0 := le_antisymm hzTop hzBottom
    have hSupport : ¬ (z 0 ≤ -(Certificate.c:ℝ) ∨ (Certificate.c:ℝ) ≤ z 0 ∨
        z 1 ≤ -(Certificate.c:ℝ) ∨ (Certificate.c:ℝ) ≤ z 1) := by
      intro h
      have hOuter := r42_serial_height_outer B p s.generation (dropLast z) h
      have hHeight := hz.2
      change (profileAt p (positiveProfile B) s.generation).height (dropLast z) < z 2 at hHeight
      rw [hOuter,hzZ] at hHeight
      exact (lt_irrefl 0) hHeight
    push Not at hSupport
    have hNum : (Certificate.c:ℝ) ≤ (251/1000:ℝ) := by
      norm_num [Certificate.c,Certificate.a,Certificate.w]
    have h0 : |z 0| ≤ (251/1000:ℝ) :=
      (abs_le.mpr ⟨hSupport.1.le,hSupport.2.1.le⟩).trans hNum
    have h1 : |z 1| ≤ (251/1000:ℝ) :=
      (abs_le.mpr ⟨hSupport.2.2.1.le,hSupport.2.2.2.le⟩).trans hNum
    have hzNorm : ‖z‖ ≤ (355/1000:ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,hzZ]
      have ha := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hb := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at ha hb
      nlinarith only [ha,hb]
    refine ⟨?_, by rw [r42_chart_plateHeight,hzZ,mul_zero]⟩
    rw [r42_chart_dist_center,mul_comm (355/1000:ℝ)]
    exact mul_le_mul_of_nonneg_left hzNorm ht.le
  · intro hOld y hy hR
    rcases (show y ∈ D ∪ siteCap p (positiveProfile B) s from hGrow ▸ hy) with h | ⟨z,hz,rfl⟩
    · have hPos := (hOld y (hR.trans (mul_le_mul_of_nonneg_right (by norm_num) ht.le))).1 h
      have hEps : 0 < (Certificate.eps:ℝ) := by norm_num [Certificate.eps]
      exact (neg_lt_zero.mpr (by positivity : 0 < 2*(Certificate.eps:ℝ)*t)).trans hPos
    · rw [r42_chart_plateHeight]
      have hDepth := (r42_serial_profile_depth B p s.generation (dropLast z)).trans_lt hz.2
      calc
        _ = t * (-(2*(Certificate.eps:ℝ))) := by dsimp [t]; ring
        _ < _ := mul_lt_mul_of_pos_left hDepth ht

#print axioms r42_serial_graft_geometry

end

end ABG4.Periodic
