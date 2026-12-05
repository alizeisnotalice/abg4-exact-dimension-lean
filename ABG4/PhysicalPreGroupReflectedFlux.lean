module

public import ABG4.PhysicalPreGroupReflectionNormalization
public import ABG4.PhysicalFiniteGroupCharge
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
namespace ABG4.PhysicalPreGroupReflectedFlux
open Set Metric Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout
  PhysicalMixedPreGroup RoundedGenerator SixFaces PhysicalGroupBallCoordinates PhysicalGroupFluxLaw
  PhysicalPreGroupReflectionData PhysicalPreGroupReflectionNormalization PhysicalCoarseAge
  WidthAgeFlux ReflectedKernel PhysicalFiniteGroupCharge PhysicalGroupCoreMass
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff Topology

noncomputable section

private theorem norm_planeEmbed (x : Ambient 2) : ‖planeEmbed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h0 : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
  have h1 : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
  have h2 : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    Fin.sum_univ_two,h0,h1,h2,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

private theorem planeEmbed_mem_unitBall {x : Ambient 2} (hx : x ∈ groupPadding) :
    planeEmbed x ∈ ball (0 : Ambient 3) 1 := by
  have hr : 0 ≤ 1/2+(Certificate.eta:ℝ) := by norm_num [Certificate.eta]
  have h := square_norm_sq hr hx
  rw [mem_ball,dist_zero_right,norm_planeEmbed]
  apply (lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 1))
  exact h.trans_lt (by norm_num [Certificate.eta])

private theorem chart_add_normal (Q : OctadicPlacement) (x : Ambient 3) (s : ℝ) :
    Q.chart (x+s • groupNormal) =
      Q.chart x+(octadicScale Q.exponent*s) • affineFaceNormal Q.frame := by
  change Q.center+octadicScale Q.exponent • Q.frame (x+s • groupNormal) =
    (Q.center+octadicScale Q.exponent • Q.frame x)+
      (octadicScale Q.exponent*s) • Q.frame groupNormal
  rw [map_add,map_smul,smul_add,smul_smul,add_assoc]

set_option maxHeartbeats 1000000 in
/-- At an actual pre-group site the reflected mixture gives an exact density
for the whole planar entrance on the padded square. -/
theorem actual_preGroup_planar_reflected_flux {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let Q := ((tree tapered p).site n).placement
    let hD := preGroup_isOpen B p k
    ∃ (ν : Measure (Ambient 3)) (s : ℝ), IsProbabilityMeasure ν ∧ 0 < s ∧
      (∀ᵐ z ∂ν, ‖z‖ ≤ 1) ∧
      ∀ {S : Set (Ambient 2)}, MeasurableSet S → S ⊆ groupPadding →
        planarEntranceMeasure hD (oldPlaneHit Q S) = paddedGroupFlux ν s S := by
  dsimp only
  let Q := ((tree tapered p).site n).placement
  let D := preGroupFluid B p k
  let t := octadicScale Q.exponent
  let u := preGroupReflectionData B p k n
  let g₀ := oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal) u
  let β : ContDiffBump (0 : Ambient 3) := ⟨1,2,by norm_num,by norm_num⟩
  let g₁ : Ambient 3 → ℝ := fun x => β x * g₀ x
  let g := g₁ ∘ Q.chart.symm
  let V := ball Q.center (1*t)
  have ht : 0 < t := octadicScale_pos _
  obtain ⟨ν,a,hν,ha,hPole,hDeriv⟩ := actual_preGroup_reflected_density B p hn
  obtain ⟨hu,hu0,hZero,hC,hLap⟩ := actual_preGroupReflectionData B p hn
  have hg₀ := (harmonicOnNhd_contDiffOn_oddHalfBallData (by norm_num : (0:ℝ) < 12/5)
    norm_groupNormal hu hu0 hZero hC hLap).2
  have hg₁ : ContDiff ℝ 2 g₁ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closedBall (0 : Ambient 3) 2
    · have hx' := closedBall_subset_ball (by norm_num : (2:ℝ) < 12/5) hx
      have hS := ((hg₀.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)) x hx').contDiffAt
        (isOpen_ball.mem_nhds hx')
      exact β.contDiff.contDiffAt.mul hS
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have hO := isClosed_closedBall.isOpen_compl.mem_nhds hx
      filter_upwards [hO] with y hy
      have hB : β y = 0 := β.zero_of_le_dist (not_lt.mp (fun h => hy (mem_closedBall.mpr h.le)))
      change β y*g₀ y = 0
      rw [hB,zero_mul]
  have hg : ContDiff ℝ 2 g := by
    apply hg₁.comp
    change ContDiff ℝ 2 (fun y : Ambient 3 => Q.frame.symm (t⁻¹ • (y-Q.center)))
    fun_prop
  have hChart (x : Ambient 3) (hx : x ∈ ball (0 : Ambient 3) 1) : Q.chart x ∈ V := by
    rw [mem_ball,chart_dist_center,mul_comm 1]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hx) ht
  have hChart' (z : Ambient 3) (hz : z ∈ V) : Q.chart.symm z ∈ ball (0 : Ambient 3) 1 := by
    have h := mem_ball.mp hz
    rw [← Q.chart.apply_symm_apply z,chart_dist_center,mul_comm 1,mul_lt_mul_iff_right₀ ht] at h
    exact mem_ball.mpr h
  have hAgree₀ (x : Ambient 3) (hx : x ∈ ball (0 : Ambient 3) 1) :
      g (Q.chart x) = g₀ x := by
    change β (Q.chart.symm (Q.chart x))*g₀ (Q.chart.symm (Q.chart x)) = _
    rw [Q.chart.symm_apply_apply,β.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
  have hHalf (z : Ambient 3) (hz : z ∈ V) :
      z ∈ D ↔ 0 < ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ := by
    apply actual_preGroup_physical_halfBall B p hn
    exact ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 12/5) ht.le) hz
  have hAgree : EqOn g (planarFluxPotential D)
      (V ∩ {z | 0 ≤ ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ}) := by
    intro z hz
    let x := Q.chart.symm z
    have hx : x ∈ ball (0 : Ambient 3) 1 := hChart' z hz.1
    have hP : 0 ≤ plateHeight groupNormal x := by
      rw [plateHeight_groupNormal]
      have hSide := hz.2
      change 0 ≤ ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ at hSide
      rw [← Q.chart.apply_symm_apply z,chart_inner_normal] at hSide
      exact nonneg_of_mul_nonneg_right hSide ht
    rw [← Q.chart.apply_symm_apply z,hAgree₀ _ hx]
    change oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal) u x = _
    rw [oddHalfBallData,ite_eq_left hP]
    exact preGroupReflectionData_eq_potential B p k n
      ((show ‖x‖ < 1 by simpa only [mem_ball,dist_zero_right] using hx).le.trans (by norm_num))
  have hNormal (x : Ambient 2) (hx : x ∈ groupPadding) :
      fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame) = a/t*groupDensity ν x := by
    let N := affineFaceNormal Q.frame
    let y := Q.chart (planeEmbed x)
    have hNear : (fun e : ℝ => g (y+e • (t • N))) =ᶠ[𝓝 0]
        fun e => g₀ (planeEmbed x+e • groupNormal) := by
      have hAF : Continuous (fun e : ℝ => planeEmbed x+e • groupNormal) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hHere : planeEmbed x+(0:ℝ) • groupNormal ∈ ball (0 : Ambient 3) 1 := by
        simpa only [zero_smul,add_zero] using planeEmbed_mem_unitBall hx
      filter_upwards [hAF.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hHere)] with e he
      have hEq := hAgree₀ _ he
      rw [chart_add_normal] at hEq
      simpa only [y,N,smul_smul,mul_comm e t,t] using hEq
    have hRay : HasDerivAt (fun e : ℝ => y+e • (t • N)) (t • N) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (t • N)).const_add y
    have hF := (hg.differentiable (by norm_num) y).hasFDerivAt
    have hF' : HasFDerivAt g (fderiv ℝ g y) (y+(0:ℝ) • (t • N)) := by simpa using hF
    have hF'' := hF'.comp_hasDerivAt 0 hRay
    have hK := hDeriv x (square_norm_sq (by norm_num [Certificate.eta]) hx)
    have hEq := (hF''.congr_of_eventuallyEq hNear.symm).unique hK
    change (fderiv ℝ g y) (t • N) = a*groupDensity ν x at hEq
    rw [map_smul,smul_eq_mul] at hEq
    apply (mul_left_cancel₀ ht.ne')
    rw [hEq]
    field_simp
  refine ⟨ν,t*a,hν,mul_pos ht ha,hPole,fun {S} hS hSP => ?_⟩
  have hSV : oldPlaneHit Q S ⊆ V := by
    rw [oldPlaneHit_eq_image]
    rintro z ⟨x,hx,rfl⟩
    exact hChart _ (planeEmbed_mem_unitBall (hSP hx))
  have hD := preGroup_isOpen B p k
  have hLo := horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k)
  have hFlux := planarEntranceMeasure_restrict_affineFace_eq Q.center Q.frame hD isOpen_ball
    subset_union_left hLo hHalf hg hAgree
  have hSet := measurableSet_oldPlaneHit Q hS
  have hTest := congrArg (fun μ : Measure (Ambient 3) => μ (oldPlaneHit Q S)) hFlux
  rw [Measure.restrict_apply hSet,Measure.restrict_apply hSet,inter_eq_left.mpr hSV,
    affineFaceDerivativeMeasure_oldPlaneHit Q hg hS] at hTest
  change _ = ENNReal.ofReal (t^2)*_ at hTest
  rw [hTest,paddedGroupFlux,withDensity_apply _ hS,Measure.restrict_restrict_of_subset hSP,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hS
  intro x hx
  change ENNReal.ofReal (t^2)*ENNReal.ofReal
    (fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame)) =
      ENNReal.ofReal (t*a*groupDensity ν x)
  rw [hNormal x (hSP hx),← ENNReal.ofReal_mul (sq_nonneg t)]
  congr 1
  field_simp

/-- The finite root experiment is dominated on all padded tests. On the
literal core its law is exact, giving the sharp normalized mass floor. -/
theorem actual_preGroup_reflected_oldPlaneLaw {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let Q := ((tree tapered p).site n).placement
    let μ := oldPlaneLaw (preGroupFluid B p k) Q
    ∃ (ν : Measure (Ambient 3)) (s : ℝ), IsProbabilityMeasure ν ∧ 0 < s ∧
      (∀ᵐ z ∂ν, ‖z‖ ≤ 1) ∧
      μ.restrict groupPadding ≤ paddedGroupFlux ν s ∧
      μ (square (Certificate.d : ℝ)) = paddedGroupFlux ν s (square (Certificate.d : ℝ)) ∧
      (Certificate.coreLower (12/5) : ℝ)*s ≤ μ.real (square (Certificate.d : ℝ)) := by
  dsimp only
  let Q := ((tree tapered p).site n).placement
  let D := preGroupFluid B p k
  let μ := oldPlaneLaw D Q
  let C := square (Certificate.d : ℝ)
  have hD := preGroup_isOpen B p k
  have hC : MeasurableSet C := measurableSet_square _
  have hCP : C ⊆ groupPadding := fun x hx i => (hx i).trans (by
    norm_num [Certificate.d,Certificate.a,Certificate.w,Certificate.eta])
  obtain ⟨ν,s,hν,hs,hPole,hF⟩ := actual_preGroup_planar_reflected_flux B p hn
  let := hν
  refine ⟨ν,s,hν,hs,hPole,?_,?_,?_⟩
  · apply Measure.le_iff.mpr
    intro S hS
    have hPad := measurableSet_square (1/2+(Certificate.eta : ℝ))
    have hCut := hS.inter hPad
    rw [Measure.restrict_apply hS]
    exact (oldPlaneLaw_le_planarEntrance hD
      (horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k)) Q hCut).trans
        ((hF hCut inter_subset_right).le.trans (measure_mono inter_subset_left))
  · rw [oldPlaneLaw_eq_planarEntrance_of_subset_footprint
        (preGroupGraft_subset_pyramid B p k) hD Q hC
        (actual_oldPlaneHit_square_subset_footprint B p n (by
          norm_num [Certificate.d,Certificate.a,Certificate.w]))]
    exact hF hC hCP
  · have hEq : μ C = paddedGroupFlux ν s C :=
      (oldPlaneLaw_eq_planarEntrance_of_subset_footprint
        (preGroupGraft_subset_pyramid B p k) hD Q hC
        (actual_oldPlaneHit_square_subset_footprint B p n (by
          norm_num [Certificate.d,Certificate.a,Certificate.w]))).trans (hF hC hCP)
    have hInt : 0 ≤ (∫ x in C, groupDensity ν x) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) hC] with x hx
      exact groupDensity_nonneg ν hPole (square_norm_sq (by norm_num [Certificate.eta]) (hCP hx))
    rw [measureReal_def,hEq,paddedGroupFlux_apply ν hPole hs.le hC hCP,
      ENNReal.toReal_ofReal (mul_nonneg hs.le hInt),mul_comm _ s]
    exact mul_le_mul_of_nonneg_left (groupDensity_core_mass_lower ν hPole) hs.le

end

end ABG4.PhysicalPreGroupReflectedFlux
