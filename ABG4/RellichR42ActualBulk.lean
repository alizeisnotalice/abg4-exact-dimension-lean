module

public import ABG4.RellichR42ThinLift
public import ABG4.RellichR42BulkEnergy
public import ABG4.RellichR42PostSitePotential

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Topology

noncomputable section

private theorem r42_normalized_gradient_memLp {D : Set Space} (hD : IsOpen D)
    {u : Space → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0) :
    MemLp (∇ u) 2 (volume.restrict (D ∩ ball 0 (469/1000 : ℝ))) := by
  let η : ContDiffBump (0:Space) := ⟨469/1000, 1, by norm_num, by norm_num⟩
  let Q := D ∩ ball 0 (469/1000 : ℝ)
  let μ : Measure Space := volume.restrict Q
  have hh := (caccioppoli_up_to_boundary hD hu huc huPos huD η.contDiff η.hasCompactSupport η.nonneg').1
  have hEq : EqOn (fun x ↦ (η x)^2 * ‖∇ u x‖^2) (fun x ↦ ‖∇ u x‖^2) Q := by
    intro x hx
    change (η x)^2 * ‖∇ u x‖^2 = ‖∇ u x‖^2
    rw [η.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_pow, one_mul]
  have hg : Measurable (∇ u) := (toDual ℝ Space).symm.continuous.measurable.comp (measurable_fderiv ℝ u)
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    ((integrableOn_congr_fun hEq (hD.inter isOpen_ball).measurableSet).mp
      (hh.mono_set inter_subset_left))

private theorem r42_numeric_energy :
    2 * ((1:ℝ)/2^97 + 4 * ((2:ℝ)^16*epsilon)^2 * 256^2 +
      (Certificate.forcing : ℝ) * ((2:ℝ)^16*epsilon)) ≤ (Certificate.W : ℝ) := by
  norm_num [epsilon, Certificate.eps, Certificate.W, Certificate.ramp,
    Certificate.U₀, Certificate.U₁, Certificate.delta, Certificate.forcing,
    Certificate.w, Certificate.invSqrtW, Certificate.sqrtEpsDivW]

/-- Quantitative bulk energy of the actual normalized R42 residual.
The comparison in the centered localization window uses its (C^2) germ;
the other inputs are geometry, the old physical right derivative, and the
(L^2) forcing estimate. -/
theorem r42_bulk_energy_of_local_comparator {D' : Set Space} {u G : Space → ℝ}
    (hD' : IsOpen D') (hu : HarmonicOnNhd u D') (huc : Continuous u)
    (huPos : ∀ y ∈ D', 0 < u y) (huZero : ∀ y ∉ D', u y = 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hG : ContDiff ℝ 2 G)
    (hThin :
      let R := D' ∩ ball 0 (469/1000:ℝ)
      let e := r42ThinLift d G
      (∀ y ∈ R, |e y| ≤ epsilon) ∧ MemLp (∇ e) 2 (volume.restrict R) ∧
      (∫ y in R, ‖∇ e y‖^2) ≤ (1:ℝ)/2^97 ∧
      tsupport (fun y ↦ (r42EnergyCutoff y)^2 * (G y + e y)) ⊆ R)
    (hSmall : ∀ y ∈ D' ∩ ball 0 (469/1000:ℝ), |u y - G y| ≤ (2:ℝ)^15 * epsilon)
    (hFb : (∫ y in D' ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤ (Certificate.forcing : ℝ)^2) :
    let Q := D' ∩ closedBall 0 (46/100:ℝ)
    IntegrableOn (fun y ↦ ‖∇ (u - G) y‖^2) Q ∧
      (∫ y in Q, ‖∇ (u - G) y‖^2) ≤ (Certificate.W : ℝ) := by
  let Ω := ball (0:Space) (469/1000)
  let R := D' ∩ Ω
  let Q := D' ∩ closedBall (0:Space) (46/100)
  let v := u - G
  let e := r42ThinLift d G
  let ζ := r42EnergyCutoff
  have hRm : MeasurableSet R := (hD'.inter isOpen_ball).measurableSet
  have hGg : Continuous (∇ G) := by
    change Continuous (fun y ↦ (toDual ℝ Space).symm (fderiv ℝ G y))
    exact (toDual ℝ Space).symm.continuous.comp (hG.continuous_fderiv (by norm_num))
  have hGgI : IntegrableOn (fun y ↦ ‖∇ G y‖^2) R :=
    ((hGg.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (469/1000:ℝ))).mono_set (inter_subset_right.trans ball_subset_closedBall)
  have hGgLp : MemLp (∇ G) 2 (volume.restrict R) :=
    (memLp_two_iff_integrable_sq_norm hGg.aestronglyMeasurable).mpr hGgI
  have huGrad := r42_normalized_gradient_memLp hD' hu huc huPos huZero
  have hvg : MemLp (∇ v) 2 (volume.restrict R) := (huGrad.sub hGgLp).ae_eq (by
    filter_upwards [ae_restrict_mem hRm] with y hy
    change ∇ u y - ∇ G y = ∇ v y
    apply (toDual ℝ Space).injective
    rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient]
    exact (fderiv_sub ((hu y hy.1).1.differentiableAt (by norm_num))
      (hG.differentiable (by norm_num) y)).symm)
  have hvLap (y : Space) (hy : y ∈ R) : (Δ v) y = -(Δ G) y := by
    rw [(hu y hy.1).1.laplacian_sub hG.contDiffAt, (hu y hy.1).2.eq_of_nhds]
    change (0:ℝ) - (Δ G) y = _
    exact zero_sub _
  have hGΔc : Continuous (Δ G) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ (fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ
        ![stdOrthonormalBasis ℝ Space i,stdOrthonormalBasis ℝ Space i]).continuous.comp
        (hG.continuous_iteratedFDeriv (by norm_num)))
  have hGΔi : IntegrableOn (fun y ↦ ((Δ G) y)^2) R :=
    ((hGΔc.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (469/1000 : ℝ))).mono_set (inter_subset_right.trans ball_subset_closedBall)
  have hGΔlp : MemLp (Δ G) 2 (volume.restrict R) :=
    (memLp_two_iff_integrable_sq hGΔc.aestronglyMeasurable).mpr hGΔi
  have hvΔlp : MemLp (Δ v) 2 (volume.restrict R) := hGΔlp.neg.ae_eq (by
    filter_upwards [ae_restrict_mem hRm] with y hy
    exact (hvLap y hy).symm)
  have hvΔb : (∫ y in R, ((Δ v) y)^2) ≤ (Certificate.forcing : ℝ)^2 := by
    refine Eq.trans_le ?_ hFb
    apply setIntegral_congr_fun hRm
    intro x hx
    change ((Δ v) x)^2 = ((Δ G) x)^2
    rw [hvLap x hx, neg_sq]
  obtain ⟨heValue, heLp, heBound, heTest⟩ := hThin
  have heC := r42ThinLift_contDiff d hT hG
  have hζC := r42EnergyCutoff_contDiff
  have hζΩ : tsupport ζ ⊆ Ω :=
    r42EnergyCutoff_tsupport.trans (closedBall_subset_ball (by norm_num))
  have hζg : Continuous (∇ ζ) := by
    change Continuous (fun y ↦ (toDual ℝ Space).symm (fderiv ℝ ζ y))
    exact (toDual ℝ Space).symm.continuous.comp (hζC.continuous_fderiv (by norm_num))
  have hqSmall : ∀ y ∈ R, |v y - e y| ≤ (2:ℝ)^16*epsilon := by
    intro y hy
    exact (abs_sub _ _).trans ((add_le_add (hSmall y hy) (heValue y hy)).trans
      (by linarith only [epsilon_pos.le]))
  have hTest := r42_lifted_weak_identity hD' isOpen_ball hu huc huPos huZero hG
    (heC.of_le (by norm_num)) (hζC.of_le (by norm_num)) r42EnergyCutoff_compact hζΩ heTest hvg hvΔlp
  have hVol := volume_r42_window_le_one (show R ⊆ Ω from inter_subset_right)
  have hVfin : volume R ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞) ≠ ⊤) hVol
  have hVolR : volume.real R ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by norm_num) hVol
  obtain ⟨hI, hBudget⟩ := r42_energy_le_of_lifted_identity hRm hVfin hVolR
    (show 0 ≤ (Certificate.forcing : ℝ) from by norm_num [Certificate.forcing, Certificate.eps, Certificate.w,
      Certificate.invSqrtW, Certificate.sqrtEpsDivW])
    (mul_nonneg (by norm_num) epsilon_pos.le) (by norm_num)
    hvg hvΔlp heLp
    (fun y _ ↦ r42EnergyCutoff_bounds y) (fun y _ ↦ r42EnergyCutoff_gradient_bound y)
    hqSmall hζC.continuous (huc.sub hG.continuous) heC.continuous hζg hvΔb heBound hTest
  have hQR : Q ⊆ R := inter_subset_inter_right D' (closedBall_subset_ball (by norm_num))
  have hQm : MeasurableSet Q := hD'.measurableSet.inter measurableSet_closedBall
  have hEq : EqOn (fun y ↦ (ζ y)^2 * ‖∇ v y‖^2) (fun y ↦ ‖∇ v y‖^2) Q := by
    intro y hy
    have hyN : ‖y‖ ≤ (46/100:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.2
    change (r42EnergyCutoff y)^2 * ‖∇ v y‖^2 = _
    rw [r42EnergyCutoff_eq_one hyN, one_pow, one_mul]
  refine ⟨(integrableOn_congr_fun hEq hQm).mp (hI.mono_set hQR), ?_⟩
  calc
    _ = ∫ y in Q, (ζ y)^2 * ‖∇ v y‖^2 := (setIntegral_congr_fun hQm hEq).symm
    _ ≤ ∫ y in R, (ζ y)^2 * ‖∇ v y‖^2 :=
      setIntegral_mono_set hI (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun _ hy ↦ hQR hy)
    _ ≤ _ := hBudget.trans r42_numeric_energy

theorem r42_actual_bulk_energy_of_window_forcing
    {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hConnected : IsConnected E) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier D ∩ E,
      ‖p - o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (p-o) = 0)
    (hOldGeometry : ∀ p, ‖p - o‖ ≤ (74/100:ℝ)*t →
      (p ∈ D ↔ 0 < plateHeight r42Normal (p-o)))
    (hDepth : ∀ p ∈ E, ‖p - o‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < plateHeight r42Normal (p-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42ComparisonField D o t lam)
    (hFb : (∫ y in r42PostSiteDomain E o t ∩ ball 0 (469/1000:ℝ),
      ((Δ G) y)^2) ≤ (Certificate.forcing : ℝ)^2) :
    let Q := r42PostSiteDomain E o t ∩ closedBall 0 (46/100:ℝ)
    IntegrableOn (fun y ↦ ‖∇ (r42Residual D E o t lam) y‖^2) Q ∧
      (∫ y in Q, ‖∇ (r42Residual D E o t lam) y‖^2) ≤ (Certificate.W : ℝ) := by
  let D' := r42PostSiteDomain E o t
  let Ω := ball (0:Space) (469/1000)
  let R := D' ∩ Ω
  let Q := D' ∩ closedBall (0:Space) (46/100)
  let u := r42PostSitePotential E o t lam
  let v := u - G
  let e := r42ThinLift d G
  let ζ := r42EnergyCutoff
  have hD' : IsOpen D' := r42PostSiteDomain_isOpen hE o t
  have hRm : MeasurableSet R := (hD'.inter isOpen_ball).measurableSet
  have hUpper' := hUpper.trans hDE
  have hu : HarmonicOnNhd u D' := r42PostSitePotential_harmonic hE hUpper' hLower o ht.ne' lam
  have huc : Continuous u := r42PostSitePotential_continuous hContE o t lam
  have huPos : ∀ y ∈ D', 0 < u y :=
    r42PostSitePotential_positive hE hConnected hUpper' hLower o ht hlam
  have huZero : ∀ y ∉ D', u y = 0 := r42PostSitePotential_zero hE o t lam
  have hGg : Continuous (∇ G) := by
    change Continuous (fun y ↦ (toDual ℝ Space).symm (fderiv ℝ G y))
    exact (toDual ℝ Space).symm.continuous.comp (hG.continuous_fderiv (by norm_num))
  have hGgI : IntegrableOn (fun y ↦ ‖∇ G y‖^2) R :=
    ((hGg.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (469/1000:ℝ))).mono_set (inter_subset_right.trans ball_subset_closedBall)
  have hGgLp : MemLp (∇ G) 2 (volume.restrict R) :=
    (memLp_two_iff_integrable_sq_norm hGg.aestronglyMeasurable).mpr hGgI
  have huGrad := r42_normalized_gradient_memLp hD' hu huc huPos huZero
  have hvg : MemLp (∇ v) 2 (volume.restrict R) := (huGrad.sub hGgLp).ae_eq (by
    filter_upwards [ae_restrict_mem hRm] with y hy
    change ∇ u y - ∇ G y = ∇ v y
    apply (toDual ℝ Space).injective
    rw [map_sub, toDual_gradient, toDual_gradient, toDual_gradient]
    exact (fderiv_sub ((hu y hy.1).1.differentiableAt (by norm_num))
      (hG.differentiable (by norm_num) y)).symm)
  have hvLap (y : Space) (hy : y ∈ R) : (Δ v) y = -(Δ G) y := by
    rw [(hu y hy.1).1.laplacian_sub hG.contDiffAt, (hu y hy.1).2.eq_of_nhds]
    change (0:ℝ) - (Δ G) y = _
    exact zero_sub _
  have hGΔc : Continuous (Δ G) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ (fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ
        ![stdOrthonormalBasis ℝ Space i,stdOrthonormalBasis ℝ Space i]).continuous.comp
        (hG.continuous_iteratedFDeriv (by norm_num)))
  have hGΔi : IntegrableOn (fun y ↦ ((Δ G) y)^2) R :=
    ((hGΔc.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (469/1000 : ℝ))).mono_set (inter_subset_right.trans ball_subset_closedBall)
  have hGΔlp : MemLp (Δ G) 2 (volume.restrict R) :=
    (memLp_two_iff_integrable_sq hGΔc.aestronglyMeasurable).mpr hGΔi
  have hvΔlp : MemLp (Δ v) 2 (volume.restrict R) := hGΔlp.neg.ae_eq (by
    filter_upwards [ae_restrict_mem hRm] with y hy
    exact (hvLap y hy).symm)
  have hvΔb : (∫ y in R, ((Δ v) y)^2) ≤ (Certificate.forcing : ℝ)^2 := by
    refine Eq.trans_le ?_ hFb
    apply setIntegral_congr_fun hRm
    intro x hx
    change ((Δ v) x)^2 = ((Δ G) x)^2
    rw [hvLap x hx, neg_sq]
  obtain ⟨heValue, heLp, heBound, heTest⟩ := r42ThinLift_budgets hD hUpper
    (fun p hp ↦ hLower p (hDE hp)) hContD ht hlam hOldGeometry hRight
    d hT hRootSlope hRootVertical hD' hGraph hG hGerm
  have heC := r42ThinLift_contDiff d hT hG
  have hζC := r42EnergyCutoff_contDiff
  have hζΩ : tsupport ζ ⊆ Ω :=
    r42EnergyCutoff_tsupport.trans (closedBall_subset_ball (by norm_num))
  have hζg : Continuous (∇ ζ) := by
    change Continuous (fun y ↦ (toDual ℝ Space).symm (fderiv ℝ ζ y))
    exact (toDual ℝ Space).symm.continuous.comp (hζC.continuous_fderiv (by norm_num))
  have hvSmall (y : Space) (hy : y ∈ R) : |v y| ≤ (2:ℝ)^15 * epsilon := by
    have hyNorm : ‖y‖ ≤ 47/100 :=
      (show ‖y‖ < (469/1000:ℝ) by simpa [Ω, mem_ball, dist_zero_right] using hy.2).le.trans
        (by norm_num)
    have hyZ := (profile_height_depth d (r42Horizontal y)).1.trans ((hGraph y hy.2).1 hy.1).le
    have h := r42Residual_value_bound hD hE hDE hUpper hLower hContD hContE hGraft o ht hlam
      hTraceGeometry hOldGeometry hDepth hRight hyNorm hy.1 hyZ
    unfold v
    rw [Pi.sub_apply, (hGerm y hyNorm).eq_of_nhds]
    convert h using 1
    unfold u r42Residual r42ComparisonField
    unfold r42PostSitePotential
    ring
  have hqSmall : ∀ y ∈ R, |v y - e y| ≤ (2:ℝ)^16*epsilon := by
    intro y hy
    exact (abs_sub _ _).trans ((add_le_add (hvSmall y hy) (heValue y hy)).trans
      (by linarith only [epsilon_pos.le]))
  have hTest := r42_lifted_weak_identity hD' isOpen_ball hu huc huPos huZero hG
    (heC.of_le (by norm_num)) (hζC.of_le (by norm_num)) r42EnergyCutoff_compact hζΩ heTest hvg hvΔlp
  have hVol := volume_r42_window_le_one (show R ⊆ Ω from inter_subset_right)
  have hVfin : volume R ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞) ≠ ⊤) hVol
  have hVolR : volume.real R ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by norm_num) hVol
  obtain ⟨hI, hBudget⟩ := r42_energy_le_of_lifted_identity hRm hVfin hVolR
    (show 0 ≤ (Certificate.forcing : ℝ) from by norm_num [Certificate.forcing, Certificate.eps, Certificate.w,
      Certificate.invSqrtW, Certificate.sqrtEpsDivW])
    (mul_nonneg (by norm_num) epsilon_pos.le) (by norm_num)
    hvg hvΔlp heLp
    (fun y _ ↦ r42EnergyCutoff_bounds y) (fun y _ ↦ r42EnergyCutoff_gradient_bound y)
    hqSmall hζC.continuous (huc.sub hG.continuous) heC.continuous hζg hvΔb heBound hTest
  have hQR : Q ⊆ R := inter_subset_inter_right D' (closedBall_subset_ball (by norm_num))
  have hQm : MeasurableSet Q := hD'.measurableSet.inter measurableSet_closedBall
  have hEq : EqOn (fun y ↦ (ζ y)^2 * ‖∇ v y‖^2)
      (fun y ↦ ‖∇ (r42Residual D E o t lam) y‖^2) Q := by
    intro y hy
    have hyN : ‖y‖ ≤ (46/100:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hy.2
    have hVg : v =ᶠ[𝓝 y] r42Residual D E o t lam := (hGerm y (hyN.trans (by norm_num))).mono
      fun x hx ↦ by
        change u x - G x = _
        rw [hx]
        unfold r42Residual r42ComparisonField
        dsimp [u, r42PostSitePotential]
        ring
    have hg_eq : ∇ v y = ∇ (r42Residual D E o t lam) y := by
      apply (toDual ℝ Space).injective
      rw [toDual_gradient, toDual_gradient, hVg.fderiv_eq]
    change (r42EnergyCutoff y)^2 * ‖∇ v y‖^2 = _
    rw [r42EnergyCutoff_eq_one hyN, one_pow, one_mul, hg_eq]
  refine ⟨(integrableOn_congr_fun hEq hQm).mp (hI.mono_set hQR), ?_⟩
  calc
    _ = ∫ y in Q, (ζ y)^2 * ‖∇ v y‖^2 := (setIntegral_congr_fun hQm hEq).symm
    _ ≤ ∫ y in R, (ζ y)^2 * ‖∇ v y‖^2 :=
      setIntegral_mono_set hI (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun _ hy ↦ hQR hy)
    _ ≤ _ := hBudget.trans r42_numeric_energy

#print axioms r42_actual_bulk_energy_of_window_forcing

end

end ABG4.Periodic
