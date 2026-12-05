module

public import ABG4.PhysicalActualFiniteAge
public import ABG4.RellichR42OrientedSite

@[expose] public section
namespace ABG4.PhysicalSerialCoreFlux
open Set Metric Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout
  RoundedGenerator SixFaces PhysicalGroupBallCoordinates PhysicalGroupFluxLaw PhysicalActualFiniteAge
  PhysicalEdgeStrip WidthAgeFlux PhysicalPotentialCorrection ReflectedKernel Periodic Rellich
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff Topology

noncomputable section

private theorem r42Plate_eq_planeEmbed (x : Ambient 2) : r42Plate x = planeEmbed x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private theorem norm_planeEmbed (x : Ambient 2) : ‖planeEmbed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h0 : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
  have h1 : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
  have h2 : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    Fin.sum_univ_two,h0,h1,h2,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

private theorem core_plane_mem_ball {x : Ambient 2} (hx : x ∈ projectedCore) :
    planeEmbed x ∈ ball (0 : Ambient 3) (2/5) := by
  have hx' : x ∈ square (Certificate.d : ℝ) := by rwa [square_d_eq_projectedCore]
  have h := square_norm_sq (by norm_num [Certificate.d,Certificate.a,Certificate.w] :
    (0:ℝ) ≤ Certificate.d) hx'
  rw [mem_ball,dist_zero_right,norm_planeEmbed]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 2/5)
  exact h.trans_lt (by norm_num [Certificate.d,Certificate.a,Certificate.w])

private theorem core_isCompact : IsCompact projectedCore := by
  have hc : IsClosed projectedCore :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  apply (isCompact_closedBall (0 : Ambient 2) (2/5)).of_isClosed_subset hc
  intro x hx
  simpa only [mem_ball,mem_closedBall,dist_zero_right,norm_planeEmbed] using
    (mem_ball.mp (core_plane_mem_ball hx)).le

set_option maxHeartbeats 1000000 in
/-- The physical serial old-plane core mass equals the old center
normalization times squared width times the normalized core flux. -/
theorem actual_serial_oldPlaneLaw_core_normalized {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hData : let Q := ((tree tapered p).site n).placement
      let D := fluidStage p (positiveProfile B) (tree tapered p).site n
      R42FlatOldSiteData (r42ChartOldProfile Q D (octadicScale Q.exponent*lam))) :
    let Q := ((tree tapered p).site n).placement
    let D := fluidStage p (positiveProfile B) (tree tapered p).site n
    oldPlaneLaw D Q projectedCore = ENNReal.ofReal
      ((lam*octadicScale Q.exponent^2)*∫ x in projectedCore, r42Alpha (r42ChartOddOld Q D lam) x) := by
  dsimp only at hData ⊢
  let T := tree tapered p
  let Q := (T.site n).placement
  let D := fluidStage p (positiveProfile B) T.site n
  let t := octadicScale Q.exponent
  let U := r42ChartOddOld Q D lam
  let u := r42ChartOldProfile Q D (t*lam)
  let β : ContDiffBump (0 : Ambient 3) := ⟨2/5,1/2,by norm_num,by norm_num⟩
  let F : Ambient 3 → ℝ := fun x => β x * U x
  let g : Ambient 3 → ℝ := fun z => (t*lam)*F (Q.chart.symm z)
  let V := ball Q.center ((2/5:ℝ)*t)
  have ht : 0 < t := octadicScale_pos _
  have htlam : 0 < t*lam := mul_pos ht hlam
  have hU : ContDiffOn ℝ (∞ : ℕ∞ω) U (ball 0 (74/100)) := hData.odd_harmonic.2
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closedBall (0 : Ambient 3) (1/2)
    · have hx' := closedBall_subset_ball (by norm_num : (1/2:ℝ) < 74/100) hx
      have hS := ((hU.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)) x hx').contDiffAt
        (isOpen_ball.mem_nhds hx')
      exact β.contDiff.contDiffAt.mul hS
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have hO := isClosed_closedBall.isOpen_compl.mem_nhds hx
      filter_upwards [hO] with y hy
      have hβ : β y = 0 := β.zero_of_le_dist (not_lt.mp (fun h => hy (mem_closedBall.mpr h.le)))
      change β y*U y = 0
      rw [hβ,zero_mul]
  have hg : ContDiff ℝ 2 g := by
    refine contDiff_const.mul (hF.comp ?_)
    change ContDiff ℝ 2 (fun z : Ambient 3 => Q.frame.symm (t⁻¹ • (z-Q.center)))
    fun_prop
  have hChart (x : Ambient 3) (hx : x ∈ ball (0 : Ambient 3) (2/5)) : Q.chart x ∈ V := by
    rw [mem_ball,chart_dist_center,mul_comm (2/5:ℝ)]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hx) ht
  have hChart' (z : Ambient 3) (hz : z ∈ V) : Q.chart.symm z ∈ ball (0 : Ambient 3) (2/5) := by
    have h := mem_ball.mp hz
    rw [← Q.chart.apply_symm_apply z,chart_dist_center,mul_comm (2/5:ℝ),mul_lt_mul_iff_right₀ ht] at h
    exact mem_ball.mpr h
  have hAgree₀ (x : Ambient 3) (hx : x ∈ ball (0 : Ambient 3) (2/5)) :
      g (Q.chart x) = (t*lam)*U x := by
    change (t*lam)*(β (Q.chart.symm (Q.chart x))*U (Q.chart.symm (Q.chart x))) = _
    rw [Q.chart.symm_apply_apply,β.one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
  have hHalf (z : Ambient 3) (hz : z ∈ V) :
      z ∈ D ↔ 0 < ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ := by
    apply actual_serial_old_physical_halfBall B p n
    exact ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num : (2/5:ℝ) ≤ 37/50) ht.le) hz
  have hAgree : EqOn g (planarFluxPotential D)
      (V ∩ {z | 0 ≤ ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ}) := by
    intro z hz
    let x := Q.chart.symm z
    have hx : x ∈ ball (0 : Ambient 3) (2/5) := hChart' z hz.1
    have hP : 0 ≤ plateHeight r42Normal x := by
      rw [r42_normal_height]
      have hSide := hz.2
      change 0 ≤ ⟪z-Q.center,affineFaceNormal Q.frame⟫_ℝ at hSide
      rw [← Q.chart.apply_symm_apply z,chart_inner_normal] at hSide
      exact nonneg_of_mul_nonneg_right hSide ht
    rw [← Q.chart.apply_symm_apply z,hAgree₀ _ hx]
    change (t*lam)*oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u x = _
    rw [oddHalfBallData,ite_eq_left hP]
    rw [show u x = r42ChartPotential Q D (t*lam) x from r42_chartOldProfile_matches Q D (t*lam)
      ((show ‖x‖ < 2/5 by simpa only [mem_ball,dist_zero_right] using hx).le.trans (by norm_num))]
    change (t*lam)*(planarFluxPotential D (Q.chart x)/(t*lam)) = _
    field_simp [htlam.ne']
    rfl
  have hFderiv (x : Ambient 2) (hx : x ∈ projectedCore) :
      fderiv ℝ F (planeEmbed x) = fderiv ℝ U (planeEmbed x) := by
    have hN : F =ᶠ[𝓝 (planeEmbed x)] U := by
      filter_upwards [isOpen_ball.mem_nhds (core_plane_mem_ball hx)] with y hy
      change β y * U y = U y
      rw [β.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
    exact hN.fderiv_eq
  let A := r42Alpha U
  have hNormal (x : Ambient 2) (hx : x ∈ projectedCore) :
      fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame) = lam*A x := by
    let y := planeEmbed x
    let z := Q.chart y
    let N := affineFaceNormal Q.frame
    have hAF : Continuous (fun e : ℝ => y+e • r42Normal) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hHere : y+(0:ℝ) • r42Normal ∈ ball (0 : Ambient 3) (2/5) := by
      simpa only [zero_smul,add_zero,y] using core_plane_mem_ball hx
    have hNear : (fun e : ℝ => g (z+e • (t • N))) =ᶠ[𝓝 0]
        fun e => (t*lam)*U (y+e • r42Normal) := by
      filter_upwards [hAF.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hHere)] with e he
      have hEq := hAgree₀ _ he
      have hAdd : Q.chart (y+e • r42Normal) = z+e • (t • N) := by
        change Q.center+t • Q.frame (y+e • r42Normal) =
          (Q.center+t • Q.frame y)+e • (t • Q.frame r42Normal)
        rw [map_add,map_smul,smul_add,smul_smul,smul_smul,mul_comm e t,add_assoc]
      rwa [hAdd] at hEq
    have hRay : HasDerivAt (fun e : ℝ => z+e • (t • N)) (t • N) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (t • N)).const_add z
    have hFr : HasFDerivAt g (fderiv ℝ g z) (z+(0:ℝ) • (t • N)) := by
      simpa only [zero_smul,add_zero] using (hg.differentiable (by norm_num) z).hasFDerivAt
    have hK : HasDerivAt (fun e : ℝ => U (y+e • r42Normal)) (A x) 0 := by
      have hy := ball_subset_ball (by norm_num : (2/5:ℝ) ≤ 74/100) (core_plane_mem_ball hx)
      have hD := (hU y hy).contDiffAt (isOpen_ball.mem_nhds hy)
      have hh := (hD.differentiableAt (by norm_num)).hasFDerivAt
      have hh' : HasFDerivAt U (fderiv ℝ U y) (y+(0:ℝ) • r42Normal) := by simpa using hh
      have hLine : HasDerivAt (fun e : ℝ => y+e • r42Normal) r42Normal 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add y
      simpa only [A,r42Alpha,r42Plate_eq_planeEmbed,y,Function.comp_def] using
        hh'.comp_hasDerivAt 0 hLine
    have hEq := ((hFr.comp_hasDerivAt 0 hRay).congr_of_eventuallyEq hNear.symm).unique
      (hK.const_mul (t*lam))
    change (fderiv ℝ g z) (t • N) = (t*lam)*A x at hEq
    rw [map_smul,smul_eq_mul,mul_assoc] at hEq
    exact mul_left_cancel₀ ht.ne' hEq
  have hPos (x : Ambient 2) (hx : x ∈ projectedCore) : 0 ≤ A x := by
    let y := planeEmbed x
    have hy := ball_subset_ball (by norm_num : (2/5:ℝ) ≤ 74/100) (core_plane_mem_ball hx)
    have hD := ((hU y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    have hPlane : plateHeight r42Normal y = 0 := by
      rw [r42_normal_height]
      change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
      exact Fin.snoc_last _ _
    change 0 ≤ fderiv ℝ U (r42Plate x) r42Normal
    rw [r42Plate_eq_planeEmbed]
    have hz : U y = 0 := by
      change oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u y = 0
      rw [oddHalfBallData,ite_eq_left hPlane.ge]
      exact hData.zero _ hPlane
    apply fderiv_apply_nonneg_of_eventually_nonneg_ray hD hz
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with e he
    have hNorm : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
    have he0 : 0 ≤ e := (mem_Ioi.mp he).le
    have hSide : 0 ≤ plateHeight r42Normal (y+e • r42Normal) := by
      rw [map_add,map_smul,hPlane,zero_add,plateHeight_apply,real_inner_self_eq_norm_sq,hNorm]
      simpa using he0
    change 0 ≤ oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u (y+e • r42Normal)
    rw [oddHalfBallData,ite_eq_left hSide]
    exact hData.nonneg _
  have hI : IntegrableOn A projectedCore := by
    let A₀ : Ambient 2 → ℝ := fun x => fderiv ℝ F (planeEmbed x) r42Normal
    have hAC : Continuous A₀ := by
      exact (((hF.fderiv_right (m := 1) (by norm_num)).continuous.comp
        (continuous_planeEmbed 2)).clm_apply continuous_const)
    have hEq : A₀ =ᵐ[volume.restrict projectedCore] A := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_projectedCore] with x hx
      change fderiv ℝ F (planeEmbed x) r42Normal = fderiv ℝ U (r42Plate x) r42Normal
      rw [r42Plate_eq_planeEmbed,hFderiv x hx]
    exact (hAC.continuousOn.integrableOn_compact core_isCompact).congr hEq
  have hDn : IsOpen D := fluidStage_open _ _ _ _
  have hG : graftStage p (positiveProfile B) T.site n ⊆ horizontalPyramid := by
    exact graftStage_subset_horizontalPyramid p (positiveProfile B) T.site (facetIncidence B p).inside_root n
  have hLo := horizontalRoot_bounded_below hG
  have hFlux := planarEntranceMeasure_restrict_affineFace_eq Q.center Q.frame hDn isOpen_ball
    subset_union_left hLo hHalf hg hAgree
  have hSet := measurableSet_oldPlaneHit Q measurableSet_projectedCore
  have hSV : oldPlaneHit Q projectedCore ⊆ V := by
    rw [oldPlaneHit_eq_image]
    rintro z ⟨x,hx,rfl⟩
    exact hChart _ (core_plane_mem_ball hx)
  have hTest := congrArg (fun μ : Measure (Ambient 3) => μ (oldPlaneHit Q projectedCore)) hFlux
  rw [Measure.restrict_apply hSet,Measure.restrict_apply hSet,inter_eq_left.mpr hSV,
    affineFaceDerivativeMeasure_oldPlaneHit Q hg measurableSet_projectedCore] at hTest
  have hWin := actual_oldPlaneHit_square_subset_footprint B p n
    (show (Certificate.d:ℝ) < 1/2 by norm_num [Certificate.d,Certificate.a,Certificate.w])
  rw [square_d_eq_projectedCore] at hWin
  rw [show oldPlaneLaw D Q projectedCore = planarEntranceMeasure hDn (oldPlaneHit Q projectedCore) from
    oldPlaneLaw_eq_planarEntrance_of_subset_footprint hG hDn Q measurableSet_projectedCore hWin,hTest]
  have hIntegral :
      (∫⁻ x in projectedCore, ENNReal.ofReal
        (fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame))) =
      ∫⁻ x in projectedCore, ENNReal.ofReal (lam*A x) := by
    apply setLIntegral_congr_fun measurableSet_projectedCore
    intro x hx
    exact congrArg ENNReal.ofReal (hNormal x hx)
  rw [hIntegral]
  have hP : 0 ≤ᵐ[volume.restrict projectedCore] fun x => lam*A x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_projectedCore] with x hx
    exact mul_nonneg hlam.le (hPos x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul lam) hP,
    integral_const_mul,← ENNReal.ofReal_mul (sq_nonneg t)]
  congr 1
  ring

end

end ABG4.PhysicalSerialCoreFlux
