module

public import ABG4.RellichR42PeriodicCore

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel
open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

private theorem r42_integrable_plate_kernel {R : ℝ} (hR : 0 < R)
    {n Y : Space} (hn : ‖n‖ = 1) (hY : ‖Y‖ < 1)
    (ν : Measure (UnitSphere 3)) [IsProbabilityMeasure ν] :
    Integrable (fun z ↦ platePoissonNormalKernel Y (platePoleDirection R n z)) ν := by
  let v := platePoleDirection R n
  have hv (z : UnitSphere 3) : ‖v z‖ ≤ 1 := norm_platePoleDirection_le_one hR hn z
  have hd (z : UnitSphere 3) : 0 < 1 + ‖Y‖^2 - 2 * ⟪Y,v z⟫_ℝ := by
    have hInner : ⟪Y,v z⟫_ℝ ≤ ‖Y‖ :=
      (real_inner_le_norm Y (v z)).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv z) (norm_nonneg Y))
    have hSq := pow_pos (sub_pos.mpr hY) 2
    nlinarith only [hInner,hSq]
  have hScale : Continuous (fun z : UnitSphere 3 ↦ R • (z : Space)) :=
    continuous_subtype_val.const_smul R
  have hvC : Continuous v := by
    change Continuous (fun z : UnitSphere 3 ↦ R⁻¹ •
      (R • (z : Space) - ⟪R • (z : Space),n⟫_ℝ • n))
    have hHeight : Continuous (fun z : UnitSphere 3 ↦ ⟪R • (z : Space),n⟫_ℝ) :=
      hScale.inner (continuous_const : Continuous (fun _ : UnitSphere 3 ↦ n))
    have hInv : Continuous (fun _ : UnitSphere 3 ↦ R⁻¹) := continuous_const
    exact hInv.smul (hScale.sub (hHeight.smul continuous_const))
  have hBase : Continuous (fun z ↦ 1 + ‖Y‖^2 - 2 * ⟪Y,v z⟫_ℝ) :=
    continuous_const.sub (continuous_const.mul (continuous_const.inner hvC))
  have hk : Continuous (fun z ↦ platePoissonNormalKernel Y (v z)) :=
    continuous_const.mul (hBase.rpow_const (fun z ↦ Or.inl (hd z).ne'))
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem r42_pair_plate_average_lower {R : ℝ} (hR : 0 < R)
    {n Y : Space} (hn : ‖n‖ = 1) (hY : ‖Y‖ < 1)
    (ν : Measure (UnitSphere 3)) [IsProbabilityMeasure ν] :
    1 - (7/2:ℝ)*‖Y‖^2 ≤
      ((∫ z, platePoissonNormalKernel Y (platePoleDirection R n z) ∂ν) +
        (∫ z, platePoissonNormalKernel (-Y) (platePoleDirection R n z) ∂ν))/2 := by
  have hP := r42_integrable_plate_kernel hR hn hY ν
  have hM := r42_integrable_plate_kernel hR hn (show ‖-Y‖ < 1 by rwa [norm_neg]) ν
  have h := integral_mono (integrable_const (μ := ν) (1 - (7/2:ℝ)*‖Y‖^2))
    ((hP.add hM).div_const 2)
    (fun z ↦ platePoissonNormalKernel_add_antipodal_lower hY
      (norm_platePoleDirection_le_one hR hn z))
  simpa only [integral_const, probReal_univ, one_smul, integral_div, Pi.add_apply,
    integral_add hP hM] using h

private theorem r42_core_plate_norm_sq (p : Phase) :
    ‖r42Plate (rellichHorizontalPoint p)‖^2 = p.1^2+p.2^2 := by
  rw [r42Plate_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rellichHorizontalPoint_apply]
  rfl

private theorem r42_core_rectangle_moment {d : ℝ} (hd : 0 ≤ d) :
    (∫ p in Icc (-d) d ×ˢ Icc (-d) d, p.1^2+p.2^2) = (8/3)*d^4 := by
  let I := Icc (-d) d
  let S := I ×ˢ I
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h1 : IntegrableOn (fun p : Phase ↦ p.1^2) S :=
    (continuous_fst.pow 2).continuousOn.integrableOn_compact hK
  have h2 : IntegrableOn (fun p : Phase ↦ p.2^2) S :=
    (continuous_snd.pow 2).continuousOn.integrableOn_compact hK
  have hX : (∫ x in I,x^2) = (2/3)*d^3 := by
    rw [show I = Icc (-d) d from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),integral_pow]
    norm_num
    ring
  have hVol : (∫ _ : ℝ in I,(1:ℝ)) = 2*d := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
      show I = Icc (-d) d from rfl, Real.volume_real_Icc_of_le (by linarith)]
    ring
  change (∫ p : Phase in S,p.1^2+p.2^2) = _
  rw [integral_add h1 h2]
  have hProd₁ := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ ↦ x^2) (fun _ ↦ (1:ℝ)) I I
  have hProd₂ := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ ↦ (1:ℝ)) (fun y ↦ y^2) I I
  simp only [mul_one,one_mul,hX,hVol] at hProd₁ hProd₂
  change (∫ p : Phase in S,p.1^2) = _ at hProd₁
  change (∫ p : Phase in S,p.2^2) = _ at hProd₂
  rw [hProd₁,hProd₂]
  ring

/-- The actual old Brownian core mass has its strict half-ball lower bound.
The antipodal average eliminates the linear term and its quadratic deficit
integrates exactly on the projected square. -/
theorem r42_actual_old_core_mass_lower
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0) :
    IntegrableOn (r42OldPhaseAlpha D o t lam) r42PeriodCoreSquare ∧
    (Certificate.coreLower (37/50):ℝ) ≤ ∫ p in r42PeriodCoreSquare,r42OldPhaseAlpha D o t lam p := by
  let S := r42PeriodCoreSquare
  let d : ℝ := Certificate.d
  let R : ℝ := 74/100
  let a := r42OldPhaseAlpha D o t lam
  let μ := (volume : Measure Phase).restrict S
  have hR : 0 < R := by norm_num [R]
  have hd : 0 ≤ d := by norm_num [d,Certificate.d,Certificate.a,Certificate.w]
  have hd' : d ≤ 1/4 := by norm_num [d,Certificate.d,Certificate.a,Certificate.w]
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hFin : volume S ≠ ⊤ := hK.measure_ne_top
  obtain ⟨A,_,hAc,_,hA⟩ :=
    r42_old_phase_weights_on_core hD hUpper hLower hCont ht hlam hOldGeometry hRight
  have hi : Integrable a μ :=
    (hAc.continuous.continuousOn.integrableOn_compact hK).congr
      (ae_restrict_mem hS |>.mono fun p hp ↦ (hA p hp).1)
  refine ⟨hi,?_⟩
  have hNeg : (fun p : Phase ↦ -p) ⁻¹' S = S := by
    ext p
    have hh (x : ℝ) : -x ∈ Icc (-d) d ↔ x ∈ Icc (-d) d := by
      change (-d ≤ -x ∧ -x ≤ d) ↔ (-d ≤ x ∧ x ≤ d)
      rw [← abs_le,← abs_le,abs_neg]
    exact and_congr (hh p.1) (hh p.2)
  have hMP : MeasurePreserving (fun p : Phase ↦ -p) μ μ := by
    have hPres : MeasurePreserving (fun p : Phase ↦ -p) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    refine ⟨hPres.measurable,?_⟩
    calc
      μ.map (fun p : Phase ↦ -p) =
          (volume.restrict ((fun p : Phase ↦ -p) ⁻¹' S)).map (fun p : Phase ↦ -p) := by
        rw [hNeg]
      _ = (volume.map (fun p : Phase ↦ -p)).restrict S :=
        (Measure.restrict_map hPres.measurable hS).symm
      _ = μ := by rw [hPres.map_eq]
  have hiNeg : Integrable (fun p ↦ a (-p)) μ :=
    (hMP.integrable_comp_emb (Homeomorph.neg Phase).measurableEmbedding).2 hi
  have hNegInt := hMP.integral_comp (Homeomorph.neg Phase).measurableEmbedding a
  let c : ℝ := (7/2)*R⁻¹^2
  obtain ⟨hc,h0,hz,hs,hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative r42Normal_norm ht hlam hRight hc h0 hz hs hl
  obtain ⟨hProb,hAvg⟩ :=
    oddHalfBallData_normal_probability_average hR r42Normal_norm hc h0 hz hs hl hNorm
  let ν := reflectedNormalMeasure R r42Normal (oldSiteProfile D o t (t*lam))
  let : IsProbabilityMeasure ν := hProb
  have hPoint (p : Phase) (hp : p ∈ S) :
      1-c*(p.1^2+p.2^2) ≤ (a p+a (-p))/2 := by
    let x := r42Plate (rellichHorizontalPoint p)
    have hdp (i : ℝ) (hi : i ∈ Icc (-d) d) : i^2 ≤ (1/4:ℝ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_le.mpr hi).trans hd') 2
    have hx : ‖x‖ < R := by
      have hSq := r42_core_plate_norm_sq p
      change ‖x‖^2 = _ at hSq
      by_contra! hx
      have h := pow_le_pow_left₀ hR.le hx 2
      have h₁ := hdp p.1 hp.1
      have h₂ := hdp p.2 hp.2
      norm_num [R] at h
      linarith only [h,hSq,h₁,h₂]
    have hPlate (q : Phase) (hq : ‖r42Plate (rellichHorizontalPoint q)‖ < R) :
        a q = ∫ z,
          platePoissonNormalKernel (R⁻¹ • r42Plate (rellichHorizontalPoint q))
            (platePoleDirection R r42Normal z) ∂ν := by
      let y := r42Plate (rellichHorizontalPoint q)
      have hBall : y ∈ ball 0 R := by simpa only [mem_ball,dist_zero_right] using hq
      have hAvg' := hAvg y hBall (r42Plate_height _)
      have hReg := (harmonicOnNhd_contDiffOn_oddHalfBallData hR r42Normal_norm hc h0 hz hs hl).2
      have hDer : DifferentiableAt ℝ (r42OddOld D o t lam) y :=
        ((hReg y hBall).contDiffAt (isOpen_ball.mem_nhds hBall)).differentiableAt (by simp)
      have hLine : HasDerivAt (fun r : ℝ ↦ y+r • r42Normal) r42Normal 0 := by
        simpa only [id_eq,one_smul] using
          ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add y
      have hF : HasFDerivAt (r42OddOld D o t lam)
          (fderiv ℝ (r42OddOld D o t lam) y) (y+(0:ℝ) • r42Normal) := by
        simpa only [zero_smul,add_zero] using hDer.hasFDerivAt
      have hSlope : HasDerivAt (fun r : ℝ ↦ r42OddOld D o t lam (y+r • r42Normal)) (a q) 0 := by
        change HasDerivAt (fun r : ℝ ↦ r42OddOld D o t lam (y+r • r42Normal))
          (fderiv ℝ (r42OddOld D o t lam) y r42Normal) 0
        exact hF.comp_hasDerivAt (0:ℝ) hLine
      exact hSlope.unique hAvg'
    have hxNeg : ‖r42Plate (rellichHorizontalPoint (-p))‖ < R := by
      rw [map_neg,map_neg,norm_neg]
      exact hx
    have hNormY : ‖R⁻¹ • x‖ = R⁻¹*‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hY : ‖R⁻¹ • x‖ < 1 := by
      rw [hNormY,← div_eq_inv_mul,div_lt_iff₀ hR,one_mul]
      exact hx
    rw [hPlate p hx,hPlate (-p) hxNeg,map_neg,map_neg,smul_neg]
    have hp := r42_pair_plate_average_lower hR r42Normal_norm hY ν
    rw [hNormY,mul_pow,r42_core_plate_norm_sq p] at hp
    simpa only [c,mul_assoc] using hp
  have hMoment : Integrable (fun p : Phase ↦ p.1^2+p.2^2) μ :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.integrableOn_compact hK
  have h := integral_mono_ae ((integrableOn_const (C := (1:ℝ)) hFin).sub (hMoment.const_mul c))
    ((hi.add hiNeg).div_const 2)
    ((ae_restrict_mem hS).mono hPoint)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (integrableOn_const hFin) (hMoment.const_mul c),integral_const_mul,
    integral_div,integral_add hi hiNeg,hNegInt,integral_const,smul_eq_mul,mul_one] at h
  change μ.real univ - c*(∫ p : Phase in S,p.1^2+p.2^2) ≤ _ at h
  have hArea : μ.real univ = 4*d^2 := by
    rw [measureReal_restrict_apply_univ, show S = Icc (-d) d ×ˢ Icc (-d) d from rfl,
      Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hMomentVal : (∫ p : Phase in S,p.1^2+p.2^2) = (8/3)*d^4 :=
    r42_core_rectangle_moment hd
  rw [hArea,hMomentVal] at h
  have hLower : (Certificate.coreLower (37/50):ℝ) = 4*d^2-c*((8/3)*d^4) := by
    push_cast [Certificate.coreLower]
    norm_num [d,c,R,Certificate.d,Certificate.a,Certificate.w]
  rw [hLower]
  linarith only [h]

/-- The same strict floor in the marked coordinates used by the site budget. -/
theorem r42_marked_old_core_mass_strict
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0) :
    (Certificate.aMin:ℝ) < ∫ p in r42MarkedCore,r42OldPhaseAlpha D o t lam (r42MarkedShift+p) := by
  have hFloor := (r42_actual_old_core_mass_lower hD hUpper hLower hCont ht hlam hOldGeometry hRight).2
  have hStrict : (Certificate.aMin:ℝ) < (Certificate.coreLower (37/50):ℝ) := by
    exact_mod_cast Certificate.entropy_cost_bound.2.2
  rw [← r42MarkedCore_translation] at hFloor
  rw [(measurePreserving_r42_phaseShift r42MarkedShift).setIntegral_image_emb
    (measurableEmbedding_addLeft r42MarkedShift)] at hFloor
  exact hStrict.trans_le hFloor

#print axioms r42_actual_old_core_mass_lower
#print axioms r42_marked_old_core_mass_strict

end
end ABG4.Periodic
