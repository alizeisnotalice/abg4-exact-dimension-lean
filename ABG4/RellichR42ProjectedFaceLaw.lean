module

public import ABG4.RellichR42FaceProjected
public import ABG4.RellichR42GraphArea

@[expose] public section

namespace ABG4.Periodic

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

/-- The exact physical entrance measure on a projected affine patch. In
unit-site projected coordinates the measure has density (t²λ J,partial_nG). -/
theorem r42_projected_entrance_of_site_face
    {E V : Set Space} (hE : IsOpen E)
    (o c : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (L : Space ≃ₗᵢ[ℝ] Space) {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hNormalized :
      ((affineFaceDerivativeMeasure c L G).restrict (r42SiteDilation o t ⁻¹' V)).map
        (r42SiteDilation o t) =
        ENNReal.ofReal ((t^2*lam)⁻¹) • (planarEntranceMeasure hE).restrict V)
    (a b₁ b₂ : ℝ) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFace : r42AffineGraph a b₁ b₂ '' S ⊆ range (affineFaceEmbed c L))
    (hChart : (r42SiteDilation o t ∘ r42AffineGraph a b₁ b₂) '' S ⊆ V) :
    let B := r42AffineGraph a b₁ b₂
    let j := Real.sqrt (1+b₁^2+b₂^2)
    let f := r42SiteDilation o t ∘ B
    (planarEntranceMeasure hE).restrict (f '' S) =
      ENNReal.ofReal (t^2*lam) •
        ((volume.restrict S).withDensity (fun x ↦
          ENNReal.ofReal (j * fderiv ℝ G (B x) (affineFaceNormal L)))).map f := by
  let B := r42AffineGraph a b₁ b₂
  let j := Real.sqrt (1+b₁^2+b₂^2)
  let f := r42SiteDilation o t ∘ B
  let A := f '' S
  let q := (volume.restrict S).withDensity (fun x ↦
    ENNReal.ofReal (j * fderiv ℝ G (B x) (affineFaceNormal L)))
  let e := measurableEmbedding_r42SiteDilation o ht.ne'
  let eB := measurableEmbedding_r42AffineGraph a b₁ b₂
  have hA : MeasurableSet A := (e.comp eB).measurableSet_image.mpr hS
  have hBA : r42SiteDilation o t ⁻¹' A = B '' S := by
    change r42SiteDilation o t ⁻¹' (f '' S) = B '' S
    ext y
    change r42SiteDilation o t y ∈ f '' S ↔ y ∈ B '' S
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,e.injective he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  have hBsub : B '' S ⊆ r42SiteDilation o t ⁻¹' V := by
    rw [← hBA]
    exact preimage_mono hChart
  have heq := congrArg (fun μ : Measure Space ↦ μ.restrict A) hNormalized
  have hNormA : q.map f =
      ENNReal.ofReal ((t^2*lam)⁻¹) • (planarEntranceMeasure hE).restrict A := by
    rw [Measure.restrict_map e.measurable hA, hBA, Measure.restrict_restrict_of_subset hBsub,
      r42_affineFaceDerivativeMeasure_restrict_graph a b₁ b₂ c L hS hFace hG,
      Measure.map_map e.measurable eB.measurable, Measure.restrict_smul,
      Measure.restrict_restrict_of_subset hChart] at heq
    exact heq
  change (planarEntranceMeasure hE).restrict A = ENNReal.ofReal (t^2*lam) • q.map f
  rw [hNormA, smul_smul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ t^2*lam),
    mul_inv_cancel₀ (by positivity : 0 < t^2*lam).ne', ENNReal.ofReal_one, one_smul]

/-- Project the physical face law back to its orthonormal unit-site base.
The graph Jacobian and the exact (t² λ) factor both appear explicitly. -/
theorem r42_projected_entrance_density_of_site_face
    {E V : Set Space} (hE : IsOpen E)
    (o c : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (L : Space ≃ₗᵢ[ℝ] Space) {G : Space → ℝ} (hG : ContDiff ℝ 2 G)
    (hNormalized :
      ((affineFaceDerivativeMeasure c L G).restrict (r42SiteDilation o t ⁻¹' V)).map
        (r42SiteDilation o t) =
        ENNReal.ofReal ((t^2*lam)⁻¹) • (planarEntranceMeasure hE).restrict V)
    (a b₁ b₂ : ℝ) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFace : r42AffineGraph a b₁ b₂ '' S ⊆ range (affineFaceEmbed c L))
    (hChart : (r42SiteDilation o t ∘ r42AffineGraph a b₁ b₂) '' S ⊆ V) :
    let B := r42AffineGraph a b₁ b₂
    let j := Real.sqrt (1+b₁^2+b₂^2)
    let f := r42SiteDilation o t ∘ B
    ((planarEntranceMeasure hE).restrict (f '' S)).map (fun x ↦ r42Horizontal (t⁻¹ • (x-o))) =
      (volume.restrict S).withDensity (fun x ↦
        ENNReal.ofReal ((t^2*lam) * (j * fderiv ℝ G (B x) (affineFaceNormal L)))) := by
  let B := r42AffineGraph a b₁ b₂
  let j := Real.sqrt (1+b₁^2+b₂^2)
  let f := r42SiteDilation o t ∘ B
  let π := fun x : Space ↦ r42Horizontal (t⁻¹ • (x-o))
  let d := fun x ↦ ENNReal.ofReal (j * fderiv ℝ G (B x) (affineFaceNormal L))
  have hπ : Measurable π := (show Continuous π by unfold π; fun_prop).measurable
  have hB := (continuous_r42AffineGraph a b₁ b₂).measurable
  have hf := ((measurableEmbedding_r42SiteDilation o ht.ne').comp
    (measurableEmbedding_r42AffineGraph a b₁ b₂)).measurable
  have hdi : π ∘ f = id := by
    funext x
    change r42Horizontal (t⁻¹ • (o+t • B x-o)) = x
    rw [add_comm o, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact r42Horizontal_r42AffineGraph a b₁ b₂ x
  have hd : Measurable d := by
    have hh : Continuous (fun y ↦ fderiv ℝ G y (affineFaceNormal L)) :=
      ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    exact (measurable_const.mul (hh.measurable.comp hB)).ennreal_ofReal
  change ((planarEntranceMeasure hE).restrict (f '' S)).map π = _
  rw [r42_projected_entrance_of_site_face hE o c ht hlam L hG hNormalized a b₁ b₂ hS hFace
    hChart, Measure.map_smul _ hπ.aemeasurable, Measure.map_map hπ hf, hdi, Measure.map_id,
    ← withDensity_smul _ hd]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ t^2*lam)).symm

#print axioms r42_projected_entrance_of_site_face
#print axioms r42_projected_entrance_density_of_site_face

end

end ABG4.Periodic
