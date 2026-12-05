module

public import ABG4.RellichR42PostSitePotential
public import Harmonic.AffineFaceFlux
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace ABG4.Periodic

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

/-- The physical location of a point in the rescaled site. -/
def r42SiteDilation (o : Space) (t : ℝ) (y : Space) : Space := o + t • y

theorem measurableEmbedding_r42SiteDilation (o : Space) {t : ℝ} (ht : t ≠ 0) :
    MeasurableEmbedding (r42SiteDilation o t) :=
  (measurableEmbedding_addLeft o).comp (measurableEmbedding_const_smul₀ ht)

private theorem r42SiteDilation_affineFaceEmbed (o c : Space) (t : ℝ)
    (L : Space ≃ₗᵢ[ℝ] Space) (p : Ambient 2) :
    r42SiteDilation o t (affineFaceEmbed c L p) =
      affineFaceEmbed (r42SiteDilation o t c) L (t • p) := by
  have hp : planeEmbed (t • p) = t • planeEmbed p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) (t • p.ofLp) 0 (Fin.last 2) =
        t * Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) p.ofLp 0 (Fin.last 2)
      rw [Fin.snoc_last, Fin.snoc_last, mul_zero]
    · simp [planeEmbed, Fin.snoc_castSucc]
  rw [affineFaceEmbed, affineFaceChart_apply, affineFaceEmbed, affineFaceChart_apply, hp, map_smul]
  simp only [r42SiteDilation, smul_add, add_assoc]

/-- A two-dimensional site face acquires the exact area factor (t²)
under the physical scaling map. -/
theorem r42_map_affineFaceArea (o c : Space) {t : ℝ} (ht : 0 < t)
    (L : Space ≃ₗᵢ[ℝ] Space) :
    (affineFaceArea c L).map (r42SiteDilation o t) =
      ENNReal.ofReal ((t ^ 2)⁻¹) • affineFaceArea (r42SiteDilation o t c) L := by
  have hU : Measurable (affineFaceEmbed c L) := (isometry_affineFaceEmbed c L).continuous.measurable
  have hV : Measurable (affineFaceEmbed (r42SiteDilation o t c) L) :=
    (isometry_affineFaceEmbed (r42SiteDilation o t c) L).continuous.measurable
  unfold affineFaceArea
  rw [Measure.map_map (measurableEmbedding_r42SiteDilation o ht.ne').measurable hU]
  have heq : r42SiteDilation o t ∘ affineFaceEmbed c L =
      affineFaceEmbed (r42SiteDilation o t c) L ∘ (t • ·) :=
    funext (r42SiteDilation_affineFaceEmbed o c t L)
  rw [heq, ← Measure.map_map hV (measurable_const_smul t),
    Measure.map_addHaar_smul volume ht.ne', Measure.map_smul]
  · rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht))]
  · exact hV.aemeasurable

/-- The normalized derivative in a unit direction divides physical flux
by the normalized old slope. The length factor cancels. -/
theorem r42_fderiv_normalized_site_dilation {g : Space → ℝ} (o y v : Space)
    {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hg : DifferentiableAt ℝ g (r42SiteDilation o t y)) :
    fderiv ℝ (fun x ↦ g (r42SiteDilation o t x) / (t*lam)) y v =
      fderiv ℝ g (r42SiteDilation o t y) v / lam := by
  let L : Space →L[ℝ] Space := t • ContinuousLinearMap.id ℝ Space
  have hS : HasFDerivAt (r42SiteDilation o t) L y :=
    (L.hasFDerivAt (x := y)).const_add o
  simp only [div_eq_inv_mul]
  have hF := ((hg.hasFDerivAt.comp y hS).const_mul (t*lam)⁻¹).fderiv
  simp only [Function.comp_apply] at hF
  rw [hF]
  change (t*lam)⁻¹ * fderiv ℝ g (r42SiteDilation o t y) (t • v) = _
  rw [map_smul, smul_eq_mul]
  field_simp [ht.ne', hlam.ne']

theorem r42_map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {h : Y → ℝ≥0∞} (hh : Measurable h) :
    (μ.withDensity (h ∘ f)).map f = (μ.map f).withDensity h := by
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA,
    setLIntegral_map hA hh hf]
  rfl

/-- Push the normalized site flux to its physical face. The density
normalizes by precisely the product of the site length squared and the
old inward slope. -/
theorem r42_map_affineFaceDerivativeMeasure (o c : Space) {t lam : ℝ}
    (ht : 0 < t) (hlam : 0 < lam) (L : Space ≃ₗᵢ[ℝ] Space)
    {g : Space → ℝ} (hg : ContDiff ℝ 2 g) :
    (affineFaceDerivativeMeasure c L (fun y ↦ g (r42SiteDilation o t y) / (t*lam))).map
      (r42SiteDilation o t) =
      ENNReal.ofReal ((t^2 * lam)⁻¹) •
        affineFaceDerivativeMeasure (r42SiteDilation o t c) L g := by
  let f := r42SiteDilation o t
  let d := fun y ↦ ENNReal.ofReal (fderiv ℝ g y (affineFaceNormal L))
  have hdm : Measurable d := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).continuous.measurable.ennreal_ofReal
  have hEq : (fun y ↦ ENNReal.ofReal
      (fderiv ℝ (fun w ↦ g (f w) / (t*lam)) y (affineFaceNormal L))) =
      (ENNReal.ofReal lam⁻¹ • d) ∘ f := by
    funext y
    rw [r42_fderiv_normalized_site_dilation o y (affineFaceNormal L) ht hlam
      (hg.differentiable (by norm_num) _)]
    change ENNReal.ofReal (_ / lam) = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal _
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
  unfold affineFaceDerivativeMeasure
  rw [hEq]
  have hdsm : Measurable (ENNReal.ofReal lam⁻¹ • d) := measurable_const.mul hdm
  rw [r42_map_withDensity_comp _ (measurableEmbedding_r42SiteDilation o ht.ne').measurable hdsm]
  change ((affineFaceArea c L).map (r42SiteDilation o t)).withDensity _ = _
  rw [r42_map_affineFaceArea o c ht L, withDensity_smul_measure, withDensity_smul _ hdm, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg t)), mul_inv]

/-- The affine-face entrance law for the actual physical domain, in a
unit-site chart. Both the domain and the potential use the site scaling. -/
theorem r42_actual_normalized_entrance_restrict_affineFace
    {E V : Set Space} (hE : IsOpen E) (hV : IsOpen V)
    (hUpper : upperHalfSpace 2 ⊆ E) {H : ℝ}
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (o c : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (L : Space ≃ₗᵢ[ℝ] Space)
    (hHalf : ∀ z ∈ V, z ∈ E ↔ 0 < ⟪z - r42SiteDilation o t c, affineFaceNormal L⟫_ℝ)
    {g : Space → ℝ} (hg : ContDiff ℝ 2 g)
    (hAgree : EqOn g (planarFluxPotential E)
      (V ∩ {z | 0 ≤ ⟪z - r42SiteDilation o t c, affineFaceNormal L⟫_ℝ})) :
    ((affineFaceDerivativeMeasure c L (fun y ↦ g (r42SiteDilation o t y) / (t*lam))).restrict
      (r42SiteDilation o t ⁻¹' V)).map (r42SiteDilation o t) =
      ENNReal.ofReal ((t^2 * lam)⁻¹) • (planarEntranceMeasure hE).restrict V := by
  rw [← Measure.restrict_map (measurableEmbedding_r42SiteDilation o ht.ne').measurable hV.measurableSet,
    r42_map_affineFaceDerivativeMeasure o c ht hlam L hg, Measure.restrict_smul,
    planarEntranceMeasure_restrict_affineFace_eq _ L hE hV hUpper hLower hHalf hg hAgree]

#print axioms r42_map_affineFaceArea
#print axioms r42_fderiv_normalized_site_dilation
#print axioms r42_map_affineFaceDerivativeMeasure
#print axioms r42_actual_normalized_entrance_restrict_affineFace

end

end ABG4.Periodic
