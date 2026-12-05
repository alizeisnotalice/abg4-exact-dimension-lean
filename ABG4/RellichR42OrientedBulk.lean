module

public import ABG4.RellichR42OrientedTrace
public import ABG4.RellichR42OrientedSerialComparison

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator
open ABG4.TaperedGenerator ABG4.ActualSerialSiteNormalization ABG4.ActualSerialSiteNearGeometry
open ABG4.MixedPhaseGeometry ABG4.SixFaces ABG4.PhysicalMixedLayout
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

/-- The centered comparator's gradient can be estimated directly from the
normalized old profile in the marked coordinates. -/
theorem R42FlatOldSiteData.comparison_lift_grad {u : Space → ℝ}
    (data : R42FlatOldSiteData u) {y : Space}
    (hy : ‖y‖ ≤ 47/100) (hyz : -2*epsilon ≤ y 2) :
    ‖∇ (r42FlatComparison u) y‖ ≤ (2:ℝ)^23 := by
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  have h := norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 hn data.continuous
    data.nonneg data.zero data.smooth data.laplacian data.normalized hy
    (k := 1) (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  exact r42_flat_comparator_lift_gradient_bound data.odd_harmonic (h.trans (by norm_num))
    (fun hp ↦ data.alpha_abs_le hp)
    (fun hp ↦ ((r42Alpha_fderiv_norm_le (data.trace_regular.2 _ hp).1).trans
      (data.trace_regular.2 _ hp).2.1).trans (by norm_num)) hy hyz

/-- The (W) budget for the actual rotated post-stage potential, taking
only the (F) budget of the centered comparator as a volume input. -/
theorem r42_flat_bulk_energy_of_forcing {D : Set Space} {U u G : Space → ℝ}
    (data : SiteHarmonicData D U) (oldData : R42FlatOldSiteData u)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ), y ∈ D ↔ (profile d).height (r42Horizontal y) < y 2)
    (hG : ContDiff ℝ 2 G)
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u)
    (hSmall : ∀ y ∈ D ∩ ball 0 (469/1000:ℝ), |U y - r42FlatComparison u y| ≤ (2:ℝ)^15 * epsilon)
    (hF : (∫ y in D ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤ (Certificate.forcing : ℝ)^2) :
    let Q := D ∩ closedBall 0 (46/100:ℝ)
    IntegrableOn (fun y ↦ ‖∇ (U - r42FlatComparison u) y‖^2) Q ∧
      (∫ y in Q, ‖∇ (U - r42FlatComparison u) y‖^2) ≤ (Certificate.W : ℝ) := by
  let Q := D ∩ closedBall 0 (46/100:ℝ)
  have hGG (y : Space) (hy : ‖y‖ ≤ 47/100) (hz : -2*epsilon ≤ y 2) :
      ‖∇ G y‖ ≤ (2:ℝ)^23 := by
    rw [r42Norm_gradient_eq_fderiv, (hGerm y hy).fderiv_eq, ← r42Norm_gradient_eq_fderiv]
    exact oldData.comparison_lift_grad hy hz
  have hT₀ (x : Ambient 2) (hx : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
      |G (r42TracePoint x ((profile d).height x))| ≤ (Certificate.U₀ : ℝ) := by
    rw [(hGerm _ hx).eq_of_nhds]
    exact oldData.comparison_value_trace_budget d hT hRootSlope hRootVertical hx
  have hLift := r42ThinLift_budgets_of_comparator d hT hRootSlope data.isOpen hGraph hG hGG hT₀
  have hSmall' (y : Space) (hy : y ∈ D ∩ ball 0 (469/1000:ℝ)) :
      |U y - G y| ≤ (2:ℝ)^15 * epsilon := by
    have hN : ‖y‖ < (469/1000:ℝ) := by simpa only [mem_ball, dist_zero_right] using hy.2
    rw [(hGerm y (hN.le.trans (by norm_num))).eq_of_nhds]
    exact hSmall y hy
  obtain ⟨hI,hB⟩ := r42_bulk_energy_of_local_comparator data.isOpen data.harmonic data.continuous
    data.positive data.zero d hT hG hLift hSmall' hF
  have hm : MeasurableSet Q := data.isOpen.measurableSet.inter measurableSet_closedBall
  have hEq : EqOn (fun y ↦ ‖∇ (U - G) y‖^2)
      (fun y ↦ ‖∇ (U - r42FlatComparison u) y‖^2) Q := by
    intro y hy
    have hN : ‖y‖ ≤ (46/100:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.2
    have hEq : (U-G) =ᶠ[𝓝 y] (U-r42FlatComparison u) := (hGerm y (hN.trans (by norm_num))).mono
      (fun x hx ↦ show (U-G) x = (U-r42FlatComparison u) x by simp only [Pi.sub_apply, hx])
    change ‖∇ (U - G) y‖^2 = ‖∇ (U - r42FlatComparison u) y‖^2
    rw [r42Norm_gradient_eq_fderiv, r42Norm_gradient_eq_fderiv, hEq.fderiv_eq (𝕜 := ℝ)]
  exact ⟨(integrableOn_congr_fun hEq hm).mp hI, (setIntegral_congr_fun hm hEq).symm.trans_le hB⟩

theorem R42FlatOldSiteData.centered_forcing_budget
    {u : Space → ℝ} (data : R42FlatOldSiteData u) {D : Set Space} (hD : IsOpen D)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ D ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ}
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u) :
    (∫ y in D ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤
      (Certificate.forcing : ℝ)^2 := by
  let R := D ∩ ball (0:Space) (469/1000)
  let C := r42CartesianMeasurableEquiv
  let K := C.symm ⁻¹' R
  have hR : MeasurableSet R := (hD.inter isOpen_ball).measurableSet
  have hK : MeasurableSet K := hR.preimage C.symm.measurable
  have hNm (w : Phase × ℝ) (hw : w ∈ K) :
      ‖rellichCartesianPoint w‖ ≤ (469/1000:ℝ) :=
    (show ‖rellichCartesianPoint w‖ < (469/1000:ℝ) by
      have hh : rellichCartesianPoint w ∈ ball 0 (469/1000:ℝ) := hw.2
      simpa only [mem_ball, dist_zero_right] using hh).le
  obtain ⟨hH,hS⟩ := data.odd_harmonic
  have hA (y : Space) (hy : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100) (i : Fin 2) :
      |fderiv ℝ (r42Alpha (r42FlatOdd u) ∘ r42Horizontal) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2:ℝ)^30 := by
    have hReg := data.trace_regular.2 _ hy
    have hDiff : DifferentiableAt ℝ (r42Alpha (r42FlatOdd u)) (r42Horizontal y) := by
      have h := hReg.1.fderiv_right (m := 1) (by norm_num)
      exact ((h.comp _ r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    rw [fderiv_comp y hDiff r42Horizontal.differentiableAt, ContinuousLinearMap.comp_apply,
      r42Horizontal.fderiv, ← Real.norm_eq_abs]
    refine ((fderiv ℝ (r42Alpha (r42FlatOdd u)) (r42Horizontal y)).le_opNorm _).trans ?_
    have hN := (r42Horizontal_norm_le ((EuclideanSpace.basisFun (Fin 3) ℝ) i.castSucc)).trans_eq
      ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _)
    exact (mul_le_of_le_one_right (norm_nonneg _) hN).trans
      (((r42Alpha_fderiv_norm_le hReg.1).trans hReg.2.1).trans (by norm_num))
  have hF := r42_comparison_forcing_budget_of_old hH hS hA
    (fun _ hy ↦ data.alpha_abs_le (hy.trans (by norm_num)))
    (fun _ hy ↦ r42Alpha_laplacian_bound_of_old (data.trace_regular.2 _ hy).1
      (data.trace_regular.2 _ hy).2.2)
    (M := 469/1000) (K := K) (by norm_num) (by norm_num [epsilon, Certificate.eps]) hK
    (fun w hw ↦ by
      let y := rellichCartesianPoint w
      have hy : y ∈ R := hw
      refine ⟨(profile_height_depth d (r42Horizontal y)).1.trans
        ((hGraph y hy.2).1 hy.1).le, ?_⟩
      exact (le_abs_self (y 2)).trans ((PiLp.norm_apply_le y 2).trans (hNm w hw)))
    isCompact_r42EnergyProjection
    (fun w hw ↦ by simpa only [cartCoordinates_rellichCartesianPoint] using hproj_r42EnergyProjection (hNm w hw))
    (by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by norm_num) volume_r42EnergyProjection_le)
    (fun w hw ↦ by
      rw [r42Plate_norm_for_lift]
      exact (r42Horizontal_norm_le _).trans ((hNm w hw).trans (by norm_num)))
    (fun w hw ↦ by
      rw [mem_ball, dist_zero_right]
      exact (hNm w hw).trans_lt (by norm_num))
  have hPre : (cartCoordinates : Space → Phase × ℝ) ⁻¹' K = R := by
    change C ⁻¹' (C.symm ⁻¹' R) = R
    ext y
    simp
  let f := fun w : Phase × ℝ ↦ ((Δ (r42FlatComparison u)) (rellichCartesianPoint w))^2
  have hTransport := measurePreserving_cartCoordinates.setIntegral_preimage_emb C.measurableEmbedding f K
  change (∫ y in (cartCoordinates : Space → Phase × ℝ) ⁻¹' K, f (cartCoordinates y)) =
    ∫ w in K, f w at hTransport
  rw [hPre] at hTransport
  have hL (y : Space) (hy : y ∈ R) : (Δ G) y = (Δ (r42FlatComparison u)) y := by
    have hyN : ‖y‖ ≤ 47/100 :=
      (show ‖y‖ < (469/1000:ℝ) by simpa only [mem_ball, dist_zero_right] using hy.2).le.trans
        (by norm_num)
    exact (laplacian_congr_nhds (hGerm y hyN)).eq_of_nhds
  calc
    _ = ∫ y in R, f (cartCoordinates y) := by
      apply setIntegral_congr_fun hR
      intro x hx
      change ((Δ G) x)^2 =
        ((Δ (r42FlatComparison u)) (C.symm (C x)))^2
      rw [C.symm_apply_apply, hL x hx]
    _ = ∫ w in K, f w := hTransport
    _ ≤ _ := hF

#print axioms R42FlatOldSiteData.centered_forcing_budget
#print axioms R42FlatOldSiteData.comparison_lift_grad
#print axioms r42_flat_bulk_energy_of_forcing

end

end ABG4.Periodic
