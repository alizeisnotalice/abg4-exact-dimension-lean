module

public import ABG4.PhysicalStage
public import ABG4.RellichR42GraphArea

@[expose] public section

namespace ABG4.PhysicalRotatedFaceFlux
open Filter Set Function MeasureTheory Metric Harmonic PhysicalStage Periodic
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

private theorem map_affineFaceArea_linearIsometry
    (U L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (c : Ambient 3) :
    (affineFaceArea c L).map U = affineFaceArea (U c) (L.trans U) := by
  unfold affineFaceArea
  rw [Measure.map_map U.continuous.measurable (isometry_affineFaceEmbed c L).continuous.measurable]
  congr 1
  funext x
  exact U.map_add c (L (planeEmbed x))

private theorem r42_fderiv_comp_linearIsometry (U : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {g : Ambient 3 → ℝ} {y : Ambient 3} (hg : DifferentiableAt ℝ g (U y)) (v : Ambient 3) :
    fderiv ℝ (g ∘ U) y v = fderiv ℝ g (U y) (U v) := by
  have hU := U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y)
  exact congrArg (fun F : Ambient 3 →L[ℝ] ℝ => F v) (hg.hasFDerivAt.comp y hU).fderiv

private theorem map_affineFaceDerivativeMeasure_linearIsometry
    (U L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (c : Ambient 3)
    {g : Ambient 3 → ℝ} (hg : ContDiff ℝ 2 g) :
    (affineFaceDerivativeMeasure c L (g ∘ U)).map U =
      affineFaceDerivativeMeasure (U c) (L.trans U) g := by
  let d := fun y ↦ ENNReal.ofReal (fderiv ℝ g y (affineFaceNormal (L.trans U)))
  have hd : Measurable d := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous.measurable.ennreal_ofReal
  have hEq : (fun y ↦ ENNReal.ofReal (fderiv ℝ (g ∘ U) y (affineFaceNormal L))) = d ∘ U := by
    funext y
    rw [r42_fderiv_comp_linearIsometry U (hg.differentiable (by norm_num) _) _]
    rfl
  unfold affineFaceDerivativeMeasure
  rw [hEq,r42_map_withDensity_comp _ U.continuous.measurable hd,map_affineFaceArea_linearIsometry]

/-- The physical chart includes the actual orthonormal site frame.
Its exact pushforward factor on face flux is the squared width times
the old inward slope. -/
theorem map_affineFaceDerivativeMeasure_placement (Q : OctadicPlacement)
    (c : Ambient 3) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {lam : ℝ} (hLam : 0 < lam) {g : Ambient 3 → ℝ} (hg : ContDiff ℝ 2 g) :
    let t := octadicScale Q.exponent
    (affineFaceDerivativeMeasure c L (fun y ↦ g (Q.chart y) / (t*lam))).map Q.chart =
      ENNReal.ofReal ((t^2*lam)⁻¹) •
        affineFaceDerivativeMeasure (Q.chart c) (L.trans Q.frame) g := by
  let t := octadicScale Q.exponent
  let U := Q.frame
  let f := r42SiteDilation Q.center t
  let G := fun y ↦ g (f y)/(t*lam)
  have ht : 0 < t := octadicScale_pos _
  have hf : ContDiff ℝ 2 f := by unfold f r42SiteDilation; fun_prop
  have hG : ContDiff ℝ 2 G := (hg.comp hf).div_const _
  change (affineFaceDerivativeMeasure c L (G ∘ U)).map (f ∘ U) = _
  rw [← Measure.map_map hf.continuous.measurable U.continuous.measurable,
    map_affineFaceDerivativeMeasure_linearIsometry _ _ _ hG]
  exact r42_map_affineFaceDerivativeMeasure Q.center (U c) ht hLam (L.trans U) hg

/-- A measurable affine graph patch in actual site coordinates carries
the projected entrance density with the exact graph-area factor. -/
theorem projected_entrance_density_placement
    {E V : Set (Ambient 3)} (hE : IsOpen E) (hV : IsOpen V)
    (hUpper : upperHalfSpace 2 ⊆ E) {H : ℝ}
    (hLower : ∀ z ∈ E, -H ≤ planarHeight z) (Q : OctadicPlacement) (c : Ambient 3)
    (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) {lam : ℝ} (hLam : 0 < lam)
    (hHalf : ∀ z ∈ V, z ∈ E ↔ 0 < ⟪z-Q.chart c,affineFaceNormal (L.trans Q.frame)⟫_ℝ)
    {g : Ambient 3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hAgree : EqOn g (planarFluxPotential E)
      (V ∩ {z | 0 ≤ ⟪z-Q.chart c,affineFaceNormal (L.trans Q.frame)⟫_ℝ}))
    (a b₁ b₂ : ℝ) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFace : r42AffineGraph a b₁ b₂ '' S ⊆ range (affineFaceEmbed c L))
    (hChart : (Q.chart ∘ r42AffineGraph a b₁ b₂) '' S ⊆ V) :
    let t := octadicScale Q.exponent
    let G := fun y ↦ g (Q.chart y)/(t*lam)
    let J := Real.sqrt (1+b₁^2+b₂^2)
    let B := r42AffineGraph a b₁ b₂
    ((planarEntranceMeasure hE).restrict ((Q.chart ∘ B) '' S)).map
      (fun z ↦ r42Horizontal (Q.chart.symm z)) =
      (volume.restrict S).withDensity (fun x ↦
        ENNReal.ofReal ((t^2*lam)*(J*fderiv ℝ G (B x) (affineFaceNormal L)))) := by
  let t := octadicScale Q.exponent
  let G := fun y ↦ g (Q.chart y)/(t*lam)
  let J := Real.sqrt (1+b₁^2+b₂^2)
  let B := r42AffineGraph a b₁ b₂
  let f := Q.chart ∘ B
  let A := f '' S
  let π := fun z ↦ r42Horizontal (Q.chart.symm z)
  let d := fun x ↦ ENNReal.ofReal (J*fderiv ℝ G (B x) (affineFaceNormal L))
  have ht := octadicScale_pos Q.exponent
  have hQ : ContDiff ℝ 2 (Q.chart : Ambient 3 → Ambient 3) := by
    change ContDiff ℝ 2 (fun x ↦ Q.center+t • Q.frame x)
    fun_prop
  have hG : ContDiff ℝ 2 G := (hg.comp hQ).div_const _
  have hEmb : MeasurableEmbedding f :=
    Q.chart.toMeasurableEquiv.measurableEmbedding.comp (measurableEmbedding_r42AffineGraph a b₁ b₂)
  have hA : MeasurableSet A := hEmb.measurableSet_image.mpr hS
  have hπ : Measurable π := r42Horizontal.continuous.measurable.comp Q.chart.symm.continuous.measurable
  have hBA : Q.chart ⁻¹' A = B '' S := by
    ext y
    change Q.chart y ∈ f '' S ↔ y ∈ B '' S
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,Q.chart.injective he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  have hTest := planarEntranceMeasure_restrict_affineFace_eq (Q.chart c) (L.trans Q.frame)
    hE hV hUpper hLower hHalf hg hAgree
  have hNorm :
      ((affineFaceDerivativeMeasure c L G).map Q.chart).restrict A =
        ENNReal.ofReal ((t^2*lam)⁻¹) • (planarEntranceMeasure hE).restrict A := by
    rw [map_affineFaceDerivativeMeasure_placement Q c L hLam hg,Measure.restrict_smul]
    rw [← Measure.restrict_restrict_of_subset hChart (μ := affineFaceDerivativeMeasure
      (Q.chart c) (L.trans Q.frame) g),← hTest,Measure.restrict_restrict_of_subset hChart]
  rw [Measure.restrict_map Q.chart.continuous.measurable hA,hBA,
    r42_affineFaceDerivativeMeasure_restrict_graph a b₁ b₂ c L hS hFace hG,
    Measure.map_map Q.chart.continuous.measurable (continuous_r42AffineGraph a b₁ b₂).measurable] at hNorm
  have hMass : (planarEntranceMeasure hE).restrict A =
      ENNReal.ofReal (t^2*lam) • ((volume.restrict S).withDensity d).map f := by
    rw [hNorm,smul_smul,← ENNReal.ofReal_mul (by positivity : 0 ≤ t^2*lam),
      mul_inv_cancel₀ (by positivity : 0 < t^2*lam).ne',ENNReal.ofReal_one,one_smul]
  have hInv : π ∘ f = id := by
    funext x
    change r42Horizontal (Q.chart.symm (Q.chart (B x))) = x
    rw [Q.chart.symm_apply_apply]
    exact r42Horizontal_r42AffineGraph a b₁ b₂ x
  have hd : Measurable d := (measurable_const.mul
    (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous.measurable.comp
      (continuous_r42AffineGraph a b₁ b₂).measurable)).ennreal_ofReal
  change ((planarEntranceMeasure hE).restrict A).map π = _
  rw [hMass,Measure.map_smul _ hπ.aemeasurable,Measure.map_map hπ hEmb.measurable,hInv,Measure.map_id,
    ← withDensity_smul _ hd]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ t^2*lam)).symm

end

end ABG4.PhysicalRotatedFaceFlux
