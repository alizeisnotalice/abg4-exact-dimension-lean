module

public import ABG4.PhysicalSerialCoreFlux
public import ABG4.RellichR42TraceOld

@[expose] public section
namespace ABG4.PhysicalSerialCoreFloor
open Set Metric Filter MeasureTheory Harmonic WidthAgeGeometry WidthAgeFlux PhysicalEdgeStrip
  PhysicalActualFiniteAge PhysicalGroupCoreMass Periodic Rellich ReflectedKernel
open scoped ENNReal InnerProductSpace RealInnerProductSpace ContDiff Topology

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

/-- A normalized flat old profile has the exact antipodal core mass floor
in the coordinates of its own serial site. -/
theorem r42_oriented_old_core_mass_lower {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
    IntegrableOn (r42Alpha U) projectedCore ∧
      (Certificate.coreLower (37/50) : ℝ) ≤ ∫ x in projectedCore, r42Alpha U x := by
  dsimp only
  let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
  let a := r42Alpha U
  let d : ℝ := Certificate.d
  let R : ℝ := 74/100
  let μ := (volume : Measure (Ambient 2)).restrict projectedCore
  let S := projectedCore
  have hR : 0 < R := by norm_num [R]
  have hd : 0 ≤ d := by norm_num [d,Certificate.d,Certificate.a,Certificate.w]
  have hd' : d ≤ 1/4 := by norm_num [d,Certificate.d,Certificate.a,Certificate.w]
  have hSquare : S = square d := square_d_eq_projectedCore.symm
  have hS : MeasurableSet S := measurableSet_projectedCore
  have hReg : ContDiffOn ℝ (∞ : ℕ∞ω) U (ball 0 R) := data.odd_harmonic.2
  have hB (x : Ambient 2) (hx : x ∈ S) : r42Plate x ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right,r42Plate_norm]
    have hx' := square_norm_sq hd (show x ∈ square d from hSquare ▸ hx)
    have h := pow_le_pow_left₀ hd hd' 2
    apply lt_of_pow_lt_pow_left₀ 2 hR.le
    exact hx'.trans_lt ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      (by norm_num [R]))
  have hD (x : Ambient 2) (hx : x ∈ S) :
      HasFDerivAt U (fderiv ℝ U (r42Plate x)) (r42Plate x) :=
    (((hReg _ (hB x hx)).contDiffAt (isOpen_ball.mem_nhds (hB x hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hk : IsCompact S := by
    have hc : IsClosed S := (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
    apply (isCompact_closedBall (0 : Ambient 2) R).of_isClosed_subset hc
    intro x hx
    have h := mem_ball.mp (hB x hx)
    change ‖r42Plate x - 0‖ < R at h
    rw [sub_zero,r42Plate_norm] at h
    simpa only [mem_closedBall,dist_zero_right] using h.le
  have hAc : ContinuousOn a S :=
    ((hReg.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).comp
      r42Plate.continuous.continuousOn hB).clm_apply continuousOn_const
  have hi : Integrable a μ := hAc.integrableOn_compact hk
  refine ⟨hi,?_⟩
  have hFin : volume S ≠ ⊤ := hk.measure_ne_top
  have hNeg : (fun x : Ambient 2 => -x) ⁻¹' S = S := by
    rw [hSquare]
    ext x
    simp [square]
  have hMP : MeasurePreserving (fun x : Ambient 2 => -x) μ μ := by
    refine ⟨continuous_neg.measurable,?_⟩
    change Measure.map Neg.neg (volume.restrict S) = volume.restrict S
    rw [← hNeg,← Measure.restrict_map continuous_neg.measurable hS,
      (Measure.measurePreserving_neg volume).map_eq,hNeg]
  have hiNeg : Integrable (fun x => a (-x)) μ :=
    (hMP.integrable_comp_emb (Homeomorph.neg (Ambient 2)).measurableEmbedding).2 hi
  have hNegInt := hMP.integral_comp (Homeomorph.neg (Ambient 2)).measurableEmbedding a
  have hNormal : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  obtain ⟨hProb,hAvg⟩ := oddHalfBallData_normal_probability_average hR hNormal
    data.continuous data.nonneg data.zero data.smooth data.laplacian data.normalized
  let ν := reflectedNormalMeasure R r42Normal u
  let _ : IsProbabilityMeasure ν := hProb
  have hPlate (x : Ambient 2) (hx : x ∈ S) :
      a x = ∫ z, platePoissonNormalKernel (R⁻¹ • r42Plate x)
        (platePoleDirection R r42Normal z) ∂ν := by
    have hLine : HasDerivAt (fun r : ℝ => r42Plate x+r • r42Normal) r42Normal 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add (r42Plate x)
    have hF : HasFDerivAt U (fderiv ℝ U (r42Plate x)) (r42Plate x+(0:ℝ) • r42Normal) := by
      simpa only [zero_smul,add_zero] using hD x hx
    have hSlope : HasDerivAt (fun r : ℝ => U (r42Plate x+r • r42Normal)) (a x) 0 := by
      simpa only [Function.comp_def,a,r42Alpha] using hF.comp_hasDerivAt (0:ℝ) hLine
    exact hSlope.unique (hAvg _ (hB x hx) (r42Plate_height x))
  let c : ℝ := (7/2)*R⁻¹^2
  have hPoint (x : Ambient 2) (hx : x ∈ S) : 1-c*‖x‖^2 ≤ (a x+a (-x))/2 := by
    have hxNeg : -x ∈ S := by
      change x ∈ (fun x : Ambient 2 => -x) ⁻¹' S
      rwa [hNeg]
    have hYnorm : ‖R⁻¹ • r42Plate x‖ = R⁻¹*‖x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),r42Plate_norm]
    have hY : ‖R⁻¹ • r42Plate x‖ < 1 := by
      rw [hYnorm,← div_eq_inv_mul,div_lt_iff₀ hR,one_mul]
      simpa only [mem_ball,dist_zero_right,r42Plate_norm] using hB x hx
    rw [hPlate x hx,hPlate (-x) hxNeg,map_neg,smul_neg]
    have hh := r42_pair_plate_average_lower hR hNormal hY ν
    rw [hYnorm,mul_pow] at hh
    simpa only [c,mul_assoc] using hh
  have hMoment : Integrable (fun x : Ambient 2 => ‖x‖^2) μ :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hk
  have h := integral_mono_ae ((integrableOn_const (C := (1:ℝ)) hFin).sub (hMoment.const_mul c))
    ((hi.add hiNeg).div_const 2) ((ae_restrict_mem hS).mono hPoint)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (integrableOn_const hFin) (hMoment.const_mul c),integral_const_mul,
    integral_div,integral_add hi hiNeg,hNegInt,integral_const,smul_eq_mul,mul_one] at h
  change μ.real univ - c*(∫ x in S, ‖x‖^2) ≤ _ at h
  have hArea : (volume projectedCore).toReal = 4*d^2 := by
    rw [show projectedCore = square d from hSquare,volume_square hd,
      ENNReal.toReal_ofReal (by positivity)]
  rw [measureReal_restrict_apply_univ,measureReal_def,hArea,hSquare,square_norm_moment hd] at h
  have hLower : (Certificate.coreLower (37/50) : ℝ) = 4*d^2-c*((8/3)*d^4) := by
    push_cast [Certificate.coreLower]
    norm_num [d,c,R,Certificate.d,Certificate.a,Certificate.w]
  rw [hLower]
  change _ ≤ ∫ x : Ambient 2, a x ∂μ
  linarith only [h]

/-- The strict numerical floor used to pay the high-site relative errors. -/
theorem r42_oriented_old_core_mass_strict {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
    (Certificate.aMin : ℝ) < ∫ x in projectedCore, r42Alpha U x := by
  have h : (Certificate.aMin : ℝ) < (Certificate.coreLower (37/50) : ℝ) := by
    exact_mod_cast Certificate.entropy_cost_bound.2.2
  exact h.trans_le (r42_oriented_old_core_mass_lower data).2

end

end ABG4.PhysicalSerialCoreFloor
