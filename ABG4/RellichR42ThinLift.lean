module

public import ABG4.RellichR42LiftField
public import ABG4.RellichR42LiftVolume
public import ABG4.RellichR42TraceBudget

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Topology

noncomputable section

/-- Smooth lift equal to the negative comparator through the actual graph. -/
def r42ThinLift {T : Phase → ℝ} (d : PeriodicGraphData T) (G : Space → ℝ) (y : Space) : ℝ :=
  -G y * r42LiftCutoff d y

theorem r42ThinLift_contDiff {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 2 (r42ThinLift d G) :=
  hG.neg.mul (r42LiftCutoff_contDiff d hT)

private theorem r42TracePoint_eta (y : Space) :
    r42TracePoint (r42Horizontal y) (y 2) = y := by
  have hEq := r42TracePoint_cartesian (cartCoordinates y).1 (y 2)
  change r42TracePoint (rellichHorizontalPoint (cartCoordinates y).1) (y 2) = _
  rw [hEq]
  ext i
  fin_cases i <;> rfl

private theorem r42TracePoint_dist_vertical (x : Ambient 2) (a b : ℝ) :
    ‖r42TracePoint x a - r42TracePoint x b‖ = |a-b| := by
  have hN : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  rw [r42TracePoint, r42TracePoint, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, hN, mul_one]

private theorem r42TracePoint_height_local (x : Ambient 2) (z : ℝ) :
    r42TracePoint x z 2 = z := by
  norm_num [r42TracePoint, r42Plate, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem r42ThinLift_support_test
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hLip : LipschitzWith 1 (taperRoot d)) {D : Set Space} {G : Space → ℝ}
    (hGraph : ∀ y ∈ ball 0 (469/1000 : ℝ),
      y ∈ D ↔ (profile d).height (r42Horizontal y) < y 2) :
    tsupport (fun y ↦ (r42EnergyCutoff y)^2 * (G y + r42ThinLift d G y)) ⊆
      D ∩ ball 0 (469/1000 : ℝ) := by
  let Φ := fun y ↦ (r42EnergyCutoff y)^2 * (G y + r42ThinLift d G y)
  let Q := {y | 4*r42MeshWidth ≤ r42VerticalDistance d y}
  have hδ : Continuous (r42VerticalDistance d) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).sub
      ((taperRoot_continuous d hT).comp r42Horizontal.continuous)
  have hQ : IsClosed Q := isClosed_le continuous_const hδ
  have hsub : tsupport Φ ⊆ tsupport r42EnergyCutoff ∩ Q := by
    apply closure_minimal _ ((isClosed_tsupport _).inter hQ)
    intro y hy
    refine ⟨subset_tsupport _ (fun hz ↦ hy (by simp [Φ,hz])), ?_⟩
    by_contra hz
    have hβ : r42LiftCutoff d y = 1 := r42LiftCutoff_eq_one d (lt_of_not_ge hz).le
    exact hy (by simp [Φ,r42ThinLift,hβ])
  intro y hy
  have hR : y ∈ ball 0 (469/1000 : ℝ) := by
    have hn := r42EnergyCutoff_tsupport (hsub hy).1
    rw [mem_closedBall, dist_zero_right] at hn
    rw [mem_ball, dist_zero_right]
    exact hn.trans_lt (by norm_num)
  have hgap := (abs_le.mp (r42_height_lift_gap d hLip (r42Horizontal y))).2
  have hs : 4*r42MeshWidth ≤ y 2 - taperRoot d (r42Horizontal y) := (hsub hy).2
  exact ⟨(hGraph y hR).2 (by linarith only [hgap,hs,r42MeshWidth_pos]), hR⟩

private theorem r42ThinLift_bounds_on_film
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ 1)
    (hLip : LipschitzWith 1 (taperRoot d)) {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGrad : ∀ y, ‖y‖ ≤ 47/100 → -2*epsilon ≤ y 2 → ‖∇ G y‖ ≤ (2:ℝ)^23)
    (hTrace : ∀ x, ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100 →
      |G (r42TracePoint x ((profile d).height x))| ≤ (Certificate.U₀ : ℝ))
    {y : Space} (hy : ‖y‖ ≤ 469/1000) (hyAbove : (profile d).height (r42Horizontal y) < y 2)
    (hyFilm : r42VerticalDistance d y ≤ 8*r42MeshWidth) :
    |r42ThinLift d G y| ≤ epsilon ∧ ‖∇ (r42ThinLift d G) y‖ ≤ (2:ℝ)^28 := by
  let x := r42Horizontal y
  let p := r42TracePoint x ((profile d).height x)
  have hDepth := profile_height_depth d x
  have hpZ : p 2 = (profile d).height x := r42TracePoint_height_local _ _
  have hpN : ‖p‖ ≤ 47/100 := by
    have hd : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
    have hdP : |(profile d).height x| ≤ 2*epsilon := by
      rw [abs_of_nonpos hDepth.2]
      linarith only [hDepth.1]
    calc
      _ ≤ ‖r42Plate x‖ + ‖(profile d).height x • r42Normal‖ := norm_add_le _ _
      _ ≤ ‖y‖ + 2*epsilon := by
        rw [r42Plate_norm_for_lift, norm_smul, Real.norm_eq_abs, hd, mul_one]
        exact add_le_add (r42Horizontal_norm_le y) hdP
      _ ≤ _ := (add_le_add hy le_rfl).trans (by norm_num [epsilon, Certificate.eps])
  have hyN : ‖y‖ ≤ 47/100 := hy.trans (by norm_num)
  have hpZ0 : -2*epsilon ≤ p 2 := hpZ.symm ▸ hDepth.1
  have hyZ0 : -2*epsilon ≤ y 2 := hDepth.1.trans hyAbove.le
  have hdy : ‖y-p‖ ≤ 11*r42MeshWidth := by
    dsimp only [p,x]
    nth_rw 1 [← r42TracePoint_eta y]
    rw [r42TracePoint_dist_vertical, abs_of_nonneg (sub_nonneg.mpr hyAbove.le)]
    have hg := (abs_le.mp (r42_height_lift_gap d hLip (r42Horizontal y))).1
    change y 2 - taperRoot d (r42Horizontal y) ≤ 8*r42MeshWidth at hyFilm
    linarith only [hg, hyFilm]
  let K := closedBall (0 : Space) (47/100) ∩ {u | -2*epsilon ≤ u 2}
  have hK : Convex ℝ K := (convex_closedBall _ _).inter
    (convex_halfSpace_ge (PiLp.projₗ 2 (fun _ : Fin 3 ↦ ℝ) (𝕜 := ℝ) 2).isLinear _)
  have hMem (u : Space) (hu : u ∈ K) : ‖fderiv ℝ G u‖ ≤ (2:ℝ)^23 := by
    rw [← r42Norm_gradient_eq_fderiv]
    exact hGrad u (by simpa [mem_closedBall, dist_zero_right] using hu.1) hu.2
  have hGdiff := hG.differentiable (by norm_num)
  have hMVT := hK.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hGdiff u) hMem
    (show p ∈ K from ⟨by simpa [mem_closedBall, dist_zero_right] using hpN, hpZ0⟩)
    (show y ∈ K from ⟨by simpa [mem_closedBall, dist_zero_right] using hyN, hyZ0⟩)
  have hGval : |G y| ≤ (2:ℝ)^27 * r42MeshWidth := by
    have hMVT' : |G y - G p| ≤ (2:ℝ)^23 * ‖y-p‖ := by
      simpa only [Real.norm_eq_abs] using hMVT
    calc
      |G y| = |G y - G p + G p| := congrArg abs (by ring)
      _ ≤ |G y - G p| + |G p| := abs_add_le _ _
      _ ≤ 2^23*(11*r42MeshWidth)+(Certificate.U₀ : ℝ) :=
        add_le_add (hMVT'.trans
          (mul_le_mul_of_nonneg_left hdy (by norm_num))) (hTrace x hpN)
      _ ≤ _ := by norm_num [r42MeshWidth, Certificate.tau, Certificate.eps, Certificate.delta, Certificate.U₀]
  have hβ := r42LiftCutoff_bounds d y
  have hβG := r42LiftCutoff_gradient_bound d hT hRootSlope y
  have hGradG := hGrad y hyN hyZ0
  refine ⟨?_, ?_⟩
  · rw [r42ThinLift, abs_mul, abs_neg, abs_of_nonneg hβ.1]
    exact ((mul_le_of_le_one_right (abs_nonneg _) hβ.2).trans hGval).trans
      (by norm_num [epsilon, r42MeshWidth, Certificate.eps, Certificate.tau, Certificate.delta])
  · have hGd := hGdiff y
    have hβd := ((r42LiftCutoff_contDiff d hT).differentiable (by norm_num)) y
    have hGdn : DifferentiableAt ℝ (fun x ↦ -G x) y := hGd.neg
    rw [r42Norm_gradient_eq_fderiv]
    change ‖fderiv ℝ (fun x ↦ -G x * r42LiftCutoff d x) y‖ ≤ _
    rw [fderiv_fun_mul hGdn hβd, show fderiv ℝ (fun x ↦ -G x) y = -fderiv ℝ G y from hGd.hasFDerivAt.neg.fderiv]
    calc
      _ ≤ |G y| * ‖∇ (r42LiftCutoff d) y‖ + (r42LiftCutoff d y)*‖∇ G y‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.1,
          norm_neg, r42Norm_gradient_eq_fderiv]
      _ ≤ ((2:ℝ)^27 * r42MeshWidth) * (1/r42MeshWidth) + (2:ℝ)^23 := by
        exact add_le_add (mul_le_mul hGval hβG (norm_nonneg _) (by
          exact mul_nonneg (by norm_num) r42MeshWidth_pos.le))
          ((mul_le_of_le_one_left (norm_nonneg _) hβ.2).trans hGradG)
      _ ≤ _ := by norm_num [r42MeshWidth, Certificate.tau, Certificate.eps, Certificate.delta]

private theorem r42ThinLift_off_film {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) {G : Space → ℝ} {y : Space}
    (hy : 8*r42MeshWidth < r42VerticalDistance d y) :
    r42ThinLift d G y = 0 ∧ ∇ (r42ThinLift d G) y = 0 := by
  have hδ : Continuous (r42VerticalDistance d) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).sub
      ((taperRoot_continuous d hT).comp r42Horizontal.continuous)
  have hEq : r42ThinLift d G =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const hδ).mem_nhds hy] with x hx
    have hx' : 8*r42MeshWidth < r42VerticalDistance d x := hx
    simp [r42ThinLift, r42LiftCutoff_eq_zero d hx'.le]
  exact ⟨hEq.eq_of_nhds, by
    apply (toDual ℝ Space).injective
    rw [toDual_gradient, hEq.fderiv_eq, fderiv_const_apply, map_zero]⟩

/-- Actual bulk lift with size at most `epsilon` and squared energy at most
(2^{-97}). The boundary plateau ensures that the comparison plus this lift
is invisible in the zero-boundary testing region. -/
theorem r42ThinLift_budgets_of_comparator
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    {D' : Set Space} (hD' : IsOpen D')
    (hGraph : ∀ y ∈ ball 0 (469/1000 : ℝ), y ∈ D' ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGG : ∀ y, ‖y‖ ≤ 47/100 → -2*epsilon ≤ y 2 → ‖∇ G y‖ ≤ (2:ℝ)^23)
    (hT₀ : ∀ x, ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100 →
      |G (r42TracePoint x ((profile d).height x))| ≤ (Certificate.U₀ : ℝ)) :
    let Q := D' ∩ ball 0 (469/1000 : ℝ)
    let e := r42ThinLift d G
    (∀ y ∈ Q, |e y| ≤ epsilon) ∧
      MemLp (∇ e) 2 (volume.restrict Q) ∧
      (∫ y in Q, ‖∇ e y‖^2) ≤ (1:ℝ)/2^97 ∧
      tsupport (fun y ↦ (r42EnergyCutoff y)^2 * (G y + e y)) ⊆ Q := by
  let Q := D' ∩ ball 0 (469/1000 : ℝ)
  let e := r42ThinLift d G
  let P := Q ∩ {y | r42VerticalDistance d y ≤ 8*r42MeshWidth}
  have hSlope₁ (x : Ambient 2) : ‖fderiv ℝ (taperRoot d) x‖ ≤ 1 :=
    (hRootSlope x).trans (by norm_num)
  have hLip : LipschitzWith 1 (taperRoot d) :=
    lipschitzWith_of_nnNorm_fderiv_le ((taperRoot_contDiff d hT).differentiable (by norm_num))
      (fun x ↦ hSlope₁ x)
  have hPbounds (y : Space) (h : y ∈ P) : |e y| ≤ epsilon ∧ ‖∇ e y‖ ≤ (2:ℝ)^28 :=
    r42ThinLift_bounds_on_film d hT hSlope₁ hLip hG hGG hT₀
      (show ‖y‖ ≤ 469/1000 from (by simpa [mem_ball, dist_zero_right] using h.1.2 : ‖y‖ < 469/1000).le)
      ((hGraph y h.1.2).1 h.1.1) h.2
  have hOutside (y : Space) (hy : y ∈ Q) (hy' : y ∉ P) : e y = 0 ∧ ∇ e y = 0 :=
    r42ThinLift_off_film d hT (lt_of_not_ge fun h ↦ hy' ⟨hy,h⟩)
  have hValue (y : Space) (hy : y ∈ Q) : |e y| ≤ epsilon := by
    by_cases hyP : y ∈ P
    · exact (hPbounds y hyP).1
    · rw [(hOutside y hy hyP).1, abs_zero]
      exact epsilon_pos.le
  have he : ContDiff ℝ 2 e := r42ThinLift_contDiff d hT hG
  have he' : Continuous (∇ e) := by
    change Continuous (fun y ↦ (toDual ℝ Space).symm (fderiv ℝ e y))
    exact (toDual ℝ Space).symm.continuous.comp (he.continuous_fderiv (by norm_num))
  have heInt : IntegrableOn (fun y ↦ ‖∇ e y‖^2) Q :=
    ((he'.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (469/1000 : ℝ))).mono_set (inter_subset_right.trans ball_subset_closedBall)
  have heLp : MemLp (∇ e) 2 (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq_norm he'.aestronglyMeasurable).mpr heInt
  have hQm : MeasurableSet Q := (hD'.inter isOpen_ball).measurableSet
  have hContδ : Continuous (r42VerticalDistance d) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).sub
      ((taperRoot_continuous d hT).comp r42Horizontal.continuous)
  have hPm : MeasurableSet P := hQm.inter (isClosed_le hContδ continuous_const).measurableSet
  have hPVol : volume P ≤ ENNReal.ofReal (11*r42MeshWidth) :=
    r42_lift_film_volume d hT inter_subset_right (fun y hy ↦ (hGraph y hy.2).1 hy.1) hLip
  have hPReal : volume.real P ≤ 11*r42MeshWidth := by
    trans (ENNReal.ofReal (11*r42MeshWidth)).toReal
    · exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hPVol
    · rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) r42MeshWidth_pos.le)]
  have heBudget : (∫ y in Q, ‖∇ e y‖^2) ≤ (1:ℝ)/2^97 := by
    have hEq : (∫ y in Q, ‖∇ e y‖^2) = ∫ y in P, ‖∇ e y‖^2 := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm (show P ⊆ Q from inter_subset_left)
      intro y hy
      rw [(hOutside y hy.1 hy.2).2, norm_zero]
      norm_num
    rw [hEq]
    have hc : IntegrableOn (fun _ : Space ↦ ((2:ℝ)^28)^2) P :=
      integrableOn_const ((ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPVol))
    calc
      _ ≤ ∫ _ : Space in P, ((2:ℝ)^28)^2 := by
        apply setIntegral_mono_on (heInt.mono_set inter_subset_left) hc hPm
        exact fun y hy ↦ (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hPbounds y hy).2
      _ = volume.real P * ((2:ℝ)^28)^2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hPReal (by norm_num)).trans (by
        norm_num [r42MeshWidth, Certificate.tau, Certificate.eps, Certificate.delta])
  exact ⟨hValue, heLp, heBudget, r42ThinLift_support_test d hT hLip hGraph⟩

theorem r42ThinLift_budgets
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootV : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    {D' : Set Space} (hD' : IsOpen D')
    (hGraph : ∀ y ∈ ball 0 (469/1000 : ℝ), y ∈ D' ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42ComparisonField D o t lam) :
    let Q := D' ∩ ball 0 (469/1000 : ℝ)
    let e := r42ThinLift d G
    (∀ y ∈ Q, |e y| ≤ epsilon) ∧ MemLp (∇ e) 2 (volume.restrict Q) ∧
      (∫ y in Q, ‖∇ e y‖^2) ≤ (1:ℝ)/2^97 ∧
      tsupport (fun y ↦ (r42EnergyCutoff y)^2 * (G y + e y)) ⊆ Q := by
  have hGG (y : Space) (hy : ‖y‖ ≤ 47/100) (hz : -2*epsilon ≤ y 2) :
      ‖∇ G y‖ ≤ (2:ℝ)^23 := by
    rw [r42Norm_gradient_eq_fderiv, (hGerm y hy).fderiv_eq, ← r42Norm_gradient_eq_fderiv]
    exact r42ComparisonField_lift_gradient_bound hD hUpper hLower hCont ht hlam hOldGeometry hRight hy hz
  have hT₀ (x : Ambient 2) (hx : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
      |G (r42TracePoint x ((profile d).height x))| ≤ (Certificate.U₀ : ℝ) := by
    rw [(hGerm _ hx).eq_of_nhds]
    exact r42_actual_comparison_value_trace_budget hD hUpper hLower hCont ht hlam hOldGeometry hRight
      d hT hRootSlope hRootV hx
  exact r42ThinLift_budgets_of_comparator d hT hRootSlope hD' hGraph hG hGG hT₀

#print axioms r42ThinLift_contDiff
#print axioms r42ThinLift_budgets

end

end ABG4.Periodic
