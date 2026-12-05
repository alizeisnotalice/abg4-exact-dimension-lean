module

public import ABG4.WidthAgeFlux

@[expose] public section
namespace ABG4.PhysicalGroupCoreMass
open Set Filter MeasureTheory Metric Harmonic PhysicalCoarseAge WidthAgeGeometry WidthAgeFlux ReflectedKernel
open scoped ENNReal InnerProductSpace RealInnerProductSpace

private theorem planeEmbed_neg (x : Ambient 2) : planeEmbed (-x) = -planeEmbed x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (0:ℝ) = -0
    simp

private theorem norm_planeEmbed (x : Ambient 2) : ‖planeEmbed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h0 : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
  have h1 : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
  have h2 : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    Fin.sum_univ_two,h0,h1,h2]
  ring

private theorem pair_groupDensity_lower (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {x : Ambient 2} (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    1-(7/2)*(5/12:ℝ)^2*‖x‖^2 ≤ (groupDensity ν x + groupDensity ν (-x))/2 := by
  let Y := planeEmbed ((5/12:ℝ) • x)
  have hNorm : ‖Y‖ = (5/12:ℝ)*‖x‖ := by
    dsimp [Y]
    rw [norm_planeEmbed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  have hY : ‖Y‖ ≤ 3/10 := by
    rw [hNorm]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ (5/12:ℝ)^2 by positivity)).trans
      (by norm_num [Certificate.eta])
  have hInt {x : Ambient 2} (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
      Integrable (measurableGroupKernel x) ν := by
    have hc := continuous_measurableGroupKernel.comp
      (show Continuous (fun p : Ambient 3 => (x,p)) from continuous_const.prodMk continuous_id)
    refine (integrable_const (6:ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [hv] with p hp
    have hK := groupKernel_le_six x p hx hp
    have hN : 0 ≤ groupKernel x p := by
      have ht : ‖planeEmbed ((5/12:ℝ) • x)‖ ≤ 3/10 := by
        rw [norm_planeEmbed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
        apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ (5/12:ℝ)^2 by positivity)).trans
          (by norm_num [Certificate.eta])
      unfold groupKernel
      exact (by norm_num : (0:ℝ) ≤ (1-3/10)/(1+3/10)^4).trans
        (platePoissonNormalKernel_bounds ht (by norm_num) hp).1
    rw [measurableGroupKernel_eq hx hp,Real.norm_of_nonneg hN]
    exact hK
  have hx' : ‖-x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := by simpa only [norm_neg]
  let A := 1-(7/2)*(5/12:ℝ)^2*‖x‖^2
  have hp : ∀ᵐ v ∂ν, 2*A ≤ measurableGroupKernel x v+measurableGroupKernel (-x) v := by
    filter_upwards [hv] with v hV
    rw [measurableGroupKernel_eq hx hV,measurableGroupKernel_eq hx' hV,groupKernel,groupKernel,
      smul_neg,planeEmbed_neg]
    have hL := platePoissonNormalKernel_add_antipodal_lower
      (v := v) (hY.trans_lt (by norm_num)) hV
    rw [hNorm,mul_pow] at hL
    change 2*A ≤ platePoissonNormalKernel Y v+platePoissonNormalKernel (-Y) v
    dsimp [A]
    linarith only [hL]
  have H := integral_mono_ae (integrable_const (2*A)) ((hInt hx).add (hInt hx')) hp
  simp only [Pi.add_apply] at H
  rw [integral_add (hInt hx) (hInt hx'),integral_const] at H
  rw [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at H
  change A ≤ (groupDensity ν x+groupDensity ν (-x))/2
  change 2*A ≤ groupDensity ν x+groupDensity ν (-x) at H
  linarith only [H]

private def coords (x : Ambient 2) : ℝ × ℝ := (x.ofLp 0,x.ofLp 1)

private theorem coords_volume_preserving : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem square_product_moment {r : ℝ} (hr : 0 ≤ r) (m n : ℕ) :
    (∫ x in square r, x.ofLp 0^m*x.ofLp 1^n) =
      ((r^(m+1)-(-r)^(m+1))/(m+1))*((r^(n+1)-(-r)^(n+1))/(n+1)) := by
  let I := Icc (-r) r
  let f : ℝ×ℝ → ℝ := fun x => x.1^m*x.2^n
  have hSquare : square r = coords ⁻¹' (I ×ˢ I) := by
    ext x
    simp [square,I,coords,Fin.forall_fin_two,abs_le]
    tauto
  have hf : Continuous f := (continuous_fst.pow m).mul (continuous_snd.pow n)
  have hMap := setIntegral_map (μ := (volume : Measure (Ambient 2))) (g := coords) (f := f)
    (s := I ×ˢ I) (measurableSet_Icc.prod measurableSet_Icc)
    hf.aestronglyMeasurable coords_volume_preserving.measurable.aemeasurable
  rw [coords_volume_preserving.map_eq,← hSquare] at hMap
  change (∫ z in I ×ˢ I, f z) = (∫ x in square r, x.ofLp 0^m*x.ofLp 1^n) at hMap
  rw [← hMap,show (volume : Measure (ℝ×ℝ)) = volume.prod volume from rfl]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => x^m) (fun y : ℝ => y^n) I I
  change (∫ z in I ×ˢ I, f z ∂volume.prod volume) = _ at h
  rw [h]
  have hOne (k : ℕ) : (∫ z in I, z^k) = (r^(k+1)-(-r)^(k+1))/(k+1) := by
    rw [show I = Icc (-r) r from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hr]),integral_pow]
  rw [hOne,hOne]

private theorem square_norm_moment {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in square r, ‖x‖^2) = (8/3)*r^4 := by
  have hv : volume (square r) ≠ ⊤ := by rw [volume_square hr]; exact ENNReal.ofReal_ne_top
  have hI (i : Fin 2) : IntegrableOn (fun x : Ambient 2 => x.ofLp i^2) (square r) := by
    have hc : Continuous (fun x : Ambient 2 => x.ofLp i^2) :=
      (PiLp.continuous_apply 2 _ i).pow 2
    refine (integrableOn_const (C := r^2) hv).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_square r)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (x.ofLp i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  simp_rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rw [integral_add (hI 0) (hI 1)]
  have h0 := square_product_moment hr 2 0
  have h1 := square_product_moment hr 0 2
  simp only [pow_zero,mul_one,one_mul] at h0 h1
  rw [h0,h1]
  ring

/-- The actual reflected group kernel has the normalized core floor used
to convert derivative times squared width into core mass. -/
theorem groupDensity_core_mass_lower (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) :
    (Certificate.coreLower (12/5) : ℝ) ≤ ∫ x in square (Certificate.d : ℝ), groupDensity ν x := by
  let r := (Certificate.d : ℝ)
  let S := square r
  let μ := (volume : Measure (Ambient 2)).restrict S
  have hr : 0 ≤ r := by norm_num [r,Certificate.d,Certificate.a,Certificate.w]
  have hR : r ≤ 1/2+(Certificate.eta:ℝ) := by
    norm_num [r,Certificate.d,Certificate.a,Certificate.w,Certificate.eta]
  have hS : MeasurableSet S := measurableSet_square _
  have hvS : volume S ≠ ⊤ := by rw [show volume S = _ from volume_square hr]; exact ENNReal.ofReal_ne_top
  have hNorm (x : Ambient 2) (hx : x ∈ S) : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 :=
    square_norm_sq (hr.trans hR) (fun i => (hx i).trans hR)
  have hi : Integrable (groupDensity ν) μ := groupDensity_integrableOn ν hv hS hvS hNorm
  have hNeg : (fun x : Ambient 2 => -x) ⁻¹' S = S := by
    ext x
    simp [S,square]
  have hMP : MeasurePreserving (fun x : Ambient 2 => -x) μ μ := by
    refine ⟨continuous_neg.measurable,?_⟩
    change Measure.map Neg.neg ((volume : Measure (Ambient 2)).restrict S) =
      (volume : Measure (Ambient 2)).restrict S
    rw [← hNeg,← Measure.restrict_map continuous_neg.measurable hS,
      (Measure.measurePreserving_neg volume).map_eq,hNeg]
  have hiNeg : Integrable (fun x => groupDensity ν (-x)) μ :=
    (hMP.integrable_comp_emb (Homeomorph.neg (Ambient 2)).measurableEmbedding).2 hi
  have hEq := hMP.integral_comp (Homeomorph.neg (Ambient 2)).measurableEmbedding (groupDensity ν)
  have hMoment : Integrable (fun x : Ambient 2 => ‖x‖^2) μ := by
    refine (integrableOn_const (C := 2*r^2) hvS).mono' (continuous_norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact square_norm_sq hr hx
  let c : ℝ := (7/2)*(5/12)^2
  have hLo : ∀ᵐ x ∂μ, 1-c*‖x‖^2 ≤ (groupDensity ν x+groupDensity ν (-x))/2 := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    exact pair_groupDensity_lower ν hv (hNorm x hx)
  have h := integral_mono_ae ((integrableOn_const (C := (1:ℝ)) hvS).sub (hMoment.const_mul c))
    ((hi.add hiNeg).div_const 2) hLo
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (integrableOn_const hvS) (hMoment.const_mul c),integral_const_mul,
    integral_div,integral_add hi hiNeg] at h
  change (∫ _ : Ambient 2, (1:ℝ) ∂μ)-c*(∫ x : Ambient 2, ‖x‖^2 ∂μ) ≤ _ at h
  rw [hEq,integral_const,smul_eq_mul,mul_one] at h
  change (volume.restrict S).real univ - c * (∫ x in square r, ‖x‖^2) ≤ _ at h
  rw [measureReal_restrict_apply_univ,measureReal_def,show volume S = _ from volume_square hr,
    ENNReal.toReal_ofReal (by positivity), square_norm_moment hr] at h
  have hLower : (Certificate.coreLower (12/5) : ℝ) = 4*r^2-c*((8/3)*r^4) := by
    push_cast [Certificate.coreLower]
    dsimp [r,c]
    ring
  rw [hLower]
  change _ ≤ ∫ x : Ambient 2, groupDensity ν x ∂μ
  linarith only [h]

end ABG4.PhysicalGroupCoreMass
