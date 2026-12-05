module

public import ABG4.RellichR42FarCapWindow
public import ABG4.RellichR42FarArea

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.Rellich
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian MeasureTheory NNReal Pointwise Topology

noncomputable section

theorem r42_laplacian_comp_similarity (o : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) (U : Space → ℝ) (x : Space) :
    (Δ (U ∘ exitSimilarity o ha L)) x = a^2 * (Δ U) (exitSimilarity o ha L x) := by
  let g := fun y : Space ↦ U (o+a • y)
  have h : U ∘ exitSimilarity o ha L = g ∘ affineFaceChart 0 L := by
    funext y
    simp [g]
  rw [h, laplacian_comp_affineFaceChart, laplacian_comp_site_dilation _ _ ha.ne']
  simp

/-- The physical old harmonic profile is transported into the rescaled,
rotated chart as a zero-extended potential with the same regularity. -/
theorem r42_site_harmonic_data_comp_similarity {D : Set Space} {U : Space → ℝ}
    (data : SiteHarmonicData D U) (o : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) :
    SiteHarmonicData ((exitSimilarity o ha L) ⁻¹' D) (U ∘ exitSimilarity o ha L) := by
  let F := exitSimilarity o ha L
  have hF : ContDiff ℝ 3 F := by
    change ContDiff ℝ 3 (fun x : Space ↦ o+a • L x)
    exact contDiff_const.add (L.contDiff.const_smul a)
  have hD := data.isOpen.preimage F.continuous
  refine ⟨hD,data.continuous.comp F.continuous,?_,data.smooth.comp hF.contDiffOn
    (fun _ h ↦ h),fun _ hx ↦ data.positive _ hx,fun _ hx ↦ data.zero _ hx⟩
  intro x hx
  refine ⟨(((data.smooth (F x) hx).contDiffAt (data.isOpen.mem_nhds hx)).of_le (by norm_num)).comp x
    (hF.contDiffAt.of_le (by norm_num)), ?_⟩
  filter_upwards [hD.mem_nhds hx] with y hy
  rw [r42_laplacian_comp_similarity, (data.harmonic (F y) hy).2.self_of_nhds]
  simp

/-- In dimension three the square of the inward derivative and the
two-dimensional Hausdorff area carry matching similarity factors. -/
theorem r42_far_similarity_area_image (o : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) (S : Set Space) :
    μHE[2] ((exitSimilarity o ha L) '' S) = ENNReal.ofReal (a^2) * μHE[2] S := by
  let shift := IsometryEquiv.addLeft o
  have h : (exitSimilarity o ha L) '' S = shift '' (a • (L '' S)) := by
    rw [← image_smul, image_image, image_image]
    rfl
  rw [h, shift.isometry.euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_smul₀ 2 ha.ne', L.isometry.euclideanHausdorffMeasure_image]
  simp only [ENNReal.smul_def, Real.nnNorm_of_nonneg ha.le, ENNReal.ofReal_pow ha.le]
  have hnn : NNReal.mk a ha.le = a.toNNReal := by
    ext
    exact (Real.coe_toNNReal _ ha.le).symm
  simpa only [ENNReal.ofReal, smul_eq_mul, ENNReal.coe_pow] using
    congrArg (fun m : ℝ≥0 ↦ (ENNReal.ofNNReal m)^2 * μHE[2] S) hnn

theorem r42_far_similarity_area_map (o : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) (S : Set Space) :
    ((μHE[2] : Measure Space).restrict ((exitSimilarity o ha L) ⁻¹' S)).map (exitSimilarity o ha L) =
      ENNReal.ofReal ((a^2)⁻¹) • (μHE[2] : Measure Space).restrict S := by
  let F := exitSimilarity o ha L
  have hn : ENNReal.ofReal (a^2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hfin : ENNReal.ofReal (a^2) ≠ ⊤ := ENNReal.ofReal_ne_top
  ext T hT
  rw [Measure.map_apply F.continuous.measurable hT,
    Measure.restrict_apply (F.continuous.measurable hT), smul_apply,
    Measure.restrict_apply hT, smul_eq_mul, ← preimage_inter]
  have h := r42_far_similarity_area_image o ha L (F ⁻¹' (T ∩ S))
  rw [show (exitSimilarity o ha L) '' (F ⁻¹' (T ∩ S)) = T ∩ S from F.surjective.image_preimage _]
    at h
  rw [ENNReal.ofReal_inv_of_pos (by positivity : 0 < a^2), h, ← mul_assoc,
    ENNReal.inv_mul_cancel hn hfin, one_mul]

theorem r42_far_similarity_flux_square
    (o : Space) {a : ℝ} (ha : 0 < a) (L : Space ≃ₗᵢ[ℝ] Space)
    {S : Set Space} {f : Space → ℝ} (hf : Measurable f) :
    let F := exitSimilarity o ha L
    let g := fun x ↦ a*f (F x)
    (IntegrableOn (fun x ↦ g x^2) (F ⁻¹' S) μHE[2] ↔
      IntegrableOn (fun x ↦ f x^2) S μHE[2]) ∧
      (∫ x in F ⁻¹' S, g x^2 ∂μHE[2]) = (∫ x in S, f x^2 ∂μHE[2]) := by
  intro F g
  have hMap := r42_far_similarity_area_map o ha L S
  let μ := (μHE[2] : Measure Space).restrict (F ⁻¹' S)
  change Measure.map F μ = ENNReal.ofReal ((a^2)⁻¹) • (μHE[2] : Measure Space).restrict S at hMap
  have hs : a^2 ≠ 0 := by positivity
  constructor
  · unfold IntegrableOn
    have h₁ := integrable_map_measure (μ := μ) (f := F) (g := fun x ↦ f x^2)
      (hf.pow_const 2).aestronglyMeasurable F.continuous.measurable.aemeasurable
    have h₂ := integrable_smul_measure (μ := (μHE[2] : Measure Space).restrict S)
      (f := fun x ↦ f x^2) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < (a^2)⁻¹))
        ENNReal.ofReal_ne_top
    have hEq : (fun x ↦ g x^2) = fun x ↦ a^2*(f (F x))^2 := by funext x; simp [g,mul_pow]
    rw [hEq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hs)]
    change Integrable ((fun x ↦ f x^2) ∘ F) μ ↔ _
    rw [← h₁, hMap, h₂]
  · change (∫ x, g x^2 ∂μ) = _
    simp only [g, mul_pow, integral_const_mul]
    rw [← integral_map F.continuous.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable,
      hMap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ (a^2)⁻¹),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- The unit inward conormal scales by the chart's spatial factor. -/
theorem r42_far_similarity_inward_derivative (o : Space) {a : ℝ} (ha : 0 < a)
    (L : Space ≃ₗᵢ[ℝ] Space) {U : Space → ℝ} (x n : Space) {q : ℝ}
    (hq : HasDerivWithinAt (fun s : ℝ ↦ U (exitSimilarity o ha L x+s • n)) q (Ici 0) 0) :
    HasDerivWithinAt (fun s : ℝ ↦ U (exitSimilarity o ha L (x+s • L.symm n)))
      (a*q) (Ici 0) 0 := by
  have hs : HasDerivWithinAt (fun s : ℝ ↦ a*s) a (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul a).hasDerivWithinAt)
  have hMaps : MapsTo (fun s : ℝ ↦ a*s) (Ici 0) (Ici 0) := fun _ h ↦ mul_nonneg ha.le h
  have h := hq.comp_of_eq 0 hs hMaps (by simp)
  convert h using 1
  · funext s
    simp only [exitSimilarity_apply,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply,
      smul_add,smul_smul,add_assoc,comp_apply]
  · ring

#print axioms r42_site_harmonic_data_comp_similarity
#print axioms r42_far_similarity_flux_square
#print axioms r42_far_similarity_inward_derivative

end

end ABG4.Periodic
