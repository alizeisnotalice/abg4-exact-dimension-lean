module

public import ABG4.ActualSerialSiteNormalization
public import ABG4.RellichR42ProjectedFaceLaw
public import ABG4.PhysicalPostProjectedAssembly

@[expose] public section

namespace ABG4.ActualSerialSiteAffine

open ActualSerialStageDensity ActualSerialSiteMass ActualSerialSiteNormalization ActualStageEntropyBalance
open Filter Harmonic MeasureTheory Metric MixedPhaseGeometry Periodic PhysicalMixedLayout PhysicalStage RoundedGenerator Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The actual planar potential in the oriented unit-site chart. -/
def unitSitePotential (B : GeneratorBounds t) (Q : OctadicPlacement) (lam : ℝ)
    (j : ℕ) (y : Ambient 3) : ℝ :=
  planarFluxPotential (stage B 1 j) (Q.chart y) / (octadicScale Q.exponent * lam)

theorem unitSite_chart_contDiff (Q : OctadicPlacement) :
    ContDiff ℝ ∞ (Q.chart : Ambient 3 → Ambient 3) := by
  change ContDiff ℝ ∞ (fun y => Q.center + octadicScale Q.exponent • Q.frame y)
  have hFrame : ContDiff ℝ ∞ (fun y : Ambient 3 => Q.frame y) :=
    Q.frame.toContinuousLinearEquiv.contDiff
  exact contDiff_const.add (hFrame.const_smul (octadicScale Q.exponent))

private theorem derivative_unitSite_chart (Q : OctadicPlacement) (y : Ambient 3) :
    HasFDerivAt (Q.chart : Ambient 3 → Ambient 3)
      (octadicScale Q.exponent • Q.frame.toContinuousLinearEquiv.toContinuousLinearMap) y :=
  ((octadicScale Q.exponent • Q.frame.toContinuousLinearEquiv.toContinuousLinearMap :
    Ambient 3 →L[ℝ] Ambient 3).hasFDerivAt (x := y)).const_add Q.center

/-- The normalized trace is the physical trace divided by the common
incident slope, even for a rotated site frame. -/
theorem fderiv_unitSite_reparametrization (Q : OctadicPlacement) {g : Ambient 3 → ℝ}
    {y v : Ambient 3} {lam : ℝ} (hlam : 0 < lam) (hg : DifferentiableAt ℝ g (Q.chart y)) :
    fderiv ℝ (fun x => g (Q.chart x) / (octadicScale Q.exponent * lam)) y v =
      fderiv ℝ g (Q.chart y) (Q.frame v) / lam := by
  have h := ((hg.hasFDerivAt.comp y (derivative_unitSite_chart Q y)).const_mul
    (octadicScale Q.exponent * lam)⁻¹).fderiv
  simp only [div_eq_inv_mul]
  simp only [Function.comp_apply] at h
  rw [h]
  change (octadicScale Q.exponent * lam)⁻¹ *
    fderiv ℝ g (Q.chart y) (octadicScale Q.exponent • Q.frame v) = _
  rw [map_smul, smul_eq_mul]
  field_simp [(octadicScale_pos Q.exponent).ne', hlam.ne']

private theorem placement_signed_height (Q : OctadicPlacement) (c y v : Ambient 3) :
    ⟪Q.chart y - Q.chart c,Q.frame v⟫_ℝ = octadicScale Q.exponent * ⟪y-c,v⟫_ℝ := by
  change ⟪Q.center + octadicScale Q.exponent • Q.frame y -
    (Q.center + octadicScale Q.exponent • Q.frame c),Q.frame v⟫_ℝ = _
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, real_inner_smul_left,
    Q.frame.inner_map_map]

/-- On every regular marked affine patch of a serial stage, the true
normalized density agrees almost everywhere with the inward derivative
of the normalized actual potential's smooth continuation. -/
theorem unitSiteDensity_eq_affine_derivative (B : GeneratorBounds t) (Q : OctadicPlacement)
    (j : ℕ) {lam : ℝ} (hlam : 0 < lam) {c : Ambient 3} {r : ℝ} (hr : 0 < r)
    (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hHalf : ∀ z ∈ ball (Q.chart c) r,
      z ∈ stage B 1 j ↔ 0 < ⟪z-Q.chart c,Q.frame (affineFaceNormal L)⟫_ℝ)
    {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hFront : A ⊆ frontier (stage B 1 j)) (hBall : A ⊆ ball (Q.chart c) (r/4)) :
    ∃ G : Ambient 3 → ℝ, ContDiff ℝ ∞ G ∧
      EqOn G (unitSitePotential B Q lam j)
        (Q.chart ⁻¹' ball (Q.chart c) (r/4) ∩
          {y | 0 ≤ ⟪y-c,affineFaceNormal L⟫_ℝ}) ∧
      unitSiteDensity B Q lam j =ᵐ[(area).restrict (Q.chart ⁻¹' A)]
        fun y => max 0 (fderiv ℝ G y (affineFaceNormal L)) := by
  let L' := L.trans Q.frame
  have hNormal : affineFaceNormal L' = Q.frame (affineFaceNormal L) := rfl
  obtain ⟨g,hg,hAgree,hRN⟩ := serialStageDensity_eq_inward_derivative B j hr L'
    (fun z hz => by rw [hNormal]; exact hHalf z hz)
  let G := fun y => g (Q.chart y) / (octadicScale Q.exponent * lam)
  refine ⟨G,(hg.comp (unitSite_chart_contDiff Q)).div_const _,?_,?_⟩
  · intro y hy
    dsimp only [G, unitSitePotential]
    congr 1
    apply hAgree
    refine ⟨ball_subset_closedBall hy.1,?_⟩
    change 0 ≤ ⟪Q.chart y-Q.chart c,affineFaceNormal L'⟫_ℝ
    rw [hNormal, placement_signed_height]
    exact mul_nonneg (octadicScale_pos _).le hy.2
  have hAB : ((area).restrict A) ≤ (siteArea B j).restrict (ball (Q.chart c) (r/4)) := by
    rw [siteArea, Measure.restrict_restrict isOpen_ball.measurableSet]
    have hSub : A ⊆ ball (Q.chart c) (r / 4) ∩ frontier (stage B 1 j) :=
      fun _ hx => ⟨hBall hx, hFront hx⟩
    exact Measure.restrict_mono hSub le_rfl
  have hPhys : serialStageDensity B j =ᵐ[(area).restrict A] (fun z =>
      max 0 (fderiv ℝ g z (affineFaceNormal L'))) := ae_mono hAB hRN
  let e := Q.chart.toMeasurableEquiv.symm
  have hNorm : ∀ᵐ y ∂((area).restrict A).map e,
      serialStageDensity B j (Q.chart y) =
        max 0 (fderiv ℝ g (Q.chart y) (affineFaceNormal L')) := by
    apply e.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hPhys] with z hz
    change serialStageDensity B j (Q.chart (Q.chart.symm z)) =
      max 0 (fderiv ℝ g (Q.chart (Q.chart.symm z)) (affineFaceNormal L'))
    rwa [Q.chart.apply_symm_apply]
  change (∀ᵐ y ∂((area).restrict A).map Q.chart.symm, _) at hNorm
  rw [placement_area_pullback Q hA, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (octadicScale_pos _))).ne'] at hNorm
  filter_upwards [hNorm] with y hy
  rw [unitSiteDensity, hy, fderiv_unitSite_reparametrization Q hlam (hg.differentiable (by simp) _),
    hNormal, div_eq_mul_inv, div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hlam.le),
    zero_mul]


/-- Pulling back the true exit flux gives the physical mass factor
(length squared times incident slope) on every measurable frontier patch. -/
theorem serialFlux_pullback (B : GeneratorBounds t) (Q : OctadicPlacement) (j : ℕ)
    {lam : ℝ} (hlam : 0 < lam) {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hFront : A ⊆ frontier (stage B 1 j)) :
    ((siteFlux B j).restrict A).map Q.chart.symm =
      ENNReal.ofReal (octadicScale Q.exponent ^ 2 * lam) •
        ((area).restrict (Q.chart ⁻¹' A)).withDensity
          (fun y => ENNReal.ofReal (unitSiteDensity B Q lam j y)) := by
  let f : Ambient 3 → ℝ≥0∞ := fun y => ENNReal.ofReal (serialStageDensity B j (Q.chart y))
  have hf : Measurable f := ((measurable_serialStageDensity B j).comp Q.chart.continuous.measurable).ennreal_ofReal
  have hComp : (fun z => ENNReal.ofReal (serialStageDensity B j z)) = f ∘ Q.chart.symm := by
    funext z
    simp only [f, Function.comp_apply, Q.chart.apply_symm_apply]
  rw [serialFlux_restrict_withDensity B j hA hFront, hComp,
    r42_map_withDensity_comp _ Q.chart.symm.continuous.measurable hf, placement_area_pullback Q hA,
    withDensity_smul_measure]
  have hNorm : f = ENNReal.ofReal lam • (fun y => ENNReal.ofReal (unitSiteDensity B Q lam j y)) := by
    funext y
    change ENNReal.ofReal (serialStageDensity B j (Q.chart y)) =
      ENNReal.ofReal lam * ENNReal.ofReal (serialStageDensity B j (Q.chart y) / lam)
    rw [← ENNReal.ofReal_mul hlam.le]
    congr 1
    field_simp [hlam.ne']
  have hD : Measurable (fun y => ENNReal.ofReal (unitSiteDensity B Q lam j y)) :=
    (((measurable_serialStageDensity B j).comp Q.chart.continuous.measurable).div_const _).ennreal_ofReal
  rw [hNorm, withDensity_smul _ hD, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- The physical serial law projected to the unit-site horizontal
variables on a marked affine graph. Its density includes the graph
Jacobian, the incident slope, and the square of the physical width. -/
theorem serialFlux_projected_marked_graph (B : GeneratorBounds t) (Q : OctadicPlacement) (j : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (a b₁ b₂ : ℝ) {S : Set (Ambient 2)}
    (hS : MeasurableSet S)
    (hFront : Q.chart '' (r42AffineGraph a b₁ b₂ '' S) ⊆ frontier (stage B 1 j)) :
    let G := r42AffineGraph a b₁ b₂
    let A := Q.chart '' (G '' S)
    ((siteFlux B j).restrict A).map (fun z => r42Horizontal (Q.chart.symm z)) =
      (volume.restrict S).withDensity
        (fun x => ENNReal.ofReal ((octadicScale Q.exponent ^ 2 * lam) *
          (Real.sqrt (1+b₁^2+b₂^2) * unitSiteDensity B Q lam j (G x)))) := by
  let G := r42AffineGraph a b₁ b₂
  let A := Q.chart '' (G '' S)
  let J := Real.sqrt (1+b₁^2+b₂^2)
  let f := fun y => ENNReal.ofReal (unitSiteDensity B Q lam j y)
  have hG := measurableEmbedding_r42AffineGraph a b₁ b₂
  have hA : MeasurableSet A := Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (hG.measurableSet_image.mpr hS)
  have hEq : Q.chart ⁻¹' A = G '' S := Q.chart.injective.preimage_image _
  have hπ := r42Horizontal.continuous.measurable
  have hf : Measurable f :=
    (((measurable_serialStageDensity B j).comp Q.chart.continuous.measurable).div_const _).ennreal_ofReal
  have hm : r42Horizontal ∘ G = id := funext (r42Horizontal_r42AffineGraph a b₁ b₂)
  change ((siteFlux B j).restrict A).map (r42Horizontal ∘ Q.chart.symm) = _
  rw [← Measure.map_map hπ Q.chart.symm.continuous.measurable, serialFlux_pullback B Q j hlam hA hFront,
    hEq, r42_affineGraphArea_restrict_eq_map, withDensity_smul_measure,
    ← r42_map_withDensity_comp _ hG.measurable hf, Measure.map_smul _ hπ.aemeasurable,
    Measure.map_smul _ hπ.aemeasurable, Measure.map_map hπ hG.measurable, hm, Measure.map_id,
    smul_smul, ← withDensity_smul _ (hf.comp hG.measurable)]
  congr 1
  funext x
  exact (by
    change (ENNReal.ofReal (octadicScale Q.exponent ^ 2 * lam) *
        ENNReal.ofReal J) * ENNReal.ofReal (unitSiteDensity B Q lam j (G x)) = _
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hlam.le)])


/-- On a marked affine patch, a nonnegative density obtained as the actual
one-sided inward derivative is the same as the unit-site RN density.
This applies to old and new affine pieces of the far atlas. -/
theorem unitSiteDensity_eq_affine_ray_density (B : GeneratorBounds t) (Q : OctadicPlacement)
    (j : ℕ) {lam : ℝ} (hlam : 0 < lam) {c : Ambient 3} {r : ℝ} (hr : 0 < r)
    (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hHalf : ∀ z ∈ ball (Q.chart c) r,
      z ∈ stage B 1 j ↔ 0 < ⟪z-Q.chart c,Q.frame (affineFaceNormal L)⟫_ℝ)
    {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hFront : A ⊆ frontier (stage B 1 j)) (hBall : A ⊆ ball (Q.chart c) (r/4))
    (hPlate : ∀ y ∈ Q.chart ⁻¹' A, ⟪y-c,affineFaceNormal L⟫_ℝ = 0)
    {f : Ambient 3 → ℝ} (hf : 0 ≤ᵐ[(area).restrict (Q.chart ⁻¹' A)] f)
    (hSlope : ∀ y ∈ Q.chart ⁻¹' A,
      HasDerivWithinAt (fun s : ℝ => unitSitePotential B Q lam j (y+s • affineFaceNormal L))
        (f y) (Ici 0) 0) :
    unitSiteDensity B Q lam j =ᵐ[(area).restrict (Q.chart ⁻¹' A)] f := by
  obtain ⟨G,hG,hAgree,hRN⟩ := unitSiteDensity_eq_affine_derivative B Q j hlam hr L hHalf hA hFront hBall
  let V := Q.chart ⁻¹' ball (Q.chart c) (r/4)
  have hV : IsOpen V := isOpen_ball.preimage Q.chart.continuous

  filter_upwards [hRN, hf, ae_restrict_mem (Q.chart.continuous.measurable hA)] with y hy hy₀ hyA
  have hyV : y ∈ V := hBall hyA
  have hDiff := hasDerivWithinAt_affineFace_inward_of_eqOn c L hV hyV (hPlate y hyA)
    (hG.differentiable (by simp) y) hAgree
  have hDerEq := (hDiff.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hSlope y hyA).derivWithin (uniqueDiffWithinAt_Ici 0))
  change unitSiteDensity B Q lam j y = f y
  rw [hy, hDerEq]
  exact max_eq_right (show 0 ≤ f y from hy₀)

/-- The unit-site surface integral on a marked affine graph is exactly
its projected base integral with the Euclidean graph Jacobian. -/
theorem integral_unnormalized_affine_graph (a b₁ b₂ : ℝ) (S : Set (Ambient 2)) (f : Ambient 3 → ℝ) :
    (∫ y in r42AffineGraph a b₁ b₂ '' S, f y ∂(area)) =
      Real.sqrt (1+b₁^2+b₂^2) * ∫ p in S, f (r42AffineGraph a b₁ b₂ p) := by
  rw [r42_affineGraphArea_restrict_eq_map, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul,
    (measurableEmbedding_r42AffineGraph a b₁ b₂).integral_map f]

/-- The true-age post-site law on one marked affine graph is the exact
projection of the same serial RN density used for entropy. -/
theorem actual_post_projected_marked_graph (B : GeneratorBounds t) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (a b₁ b₂ : ℝ) {S : Set (Ambient 2)}
    (hS : MeasurableSet S)
    (hFront : (serialPlacement t n).chart '' (r42AffineGraph a b₁ b₂ '' S) ⊆
      frontier (stage B 1 (n+1)))
    (hWin : (serialPlacement t n).chart '' (r42AffineGraph a b₁ b₂ '' S) ⊆
      SixFaces.openFootprintWindow) :
    let Q := serialPlacement t n
    let G := r42AffineGraph a b₁ b₂
    let A := Q.chart '' (G '' S)
    PhysicalEdgeFlux.eligibleProjectedPostLaw (stage B 1 (n+1)) A Q =
      (volume.restrict S).withDensity
        (fun x => ENNReal.ofReal ((octadicScale Q.exponent ^ 2 * lam) *
          (Real.sqrt (1+b₁^2+b₂^2) * unitSiteDensity B Q lam (n+1) (G x)))) := by
  let Q := serialPlacement t n
  let D := stage B 1 (n+1)
  let A := Q.chart '' (r42AffineGraph a b₁ b₂ '' S)
  let V := graftStage 1 (positiveProfile B) (tree t 1).site (n+1)
  have hA : MeasurableSet A := Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    ((measurableEmbedding_r42AffineGraph a b₁ b₂).measurableSet_image.mpr hS)
  have hD := site_open B (n+1)
  have hPyr : V ⊆ SixFaces.horizontalPyramid :=
    graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
      (facetIncidence B 1).inside_root (n+1)
  have hPatch : A ⊆ SixFaces.horizontalRootPatch V := fun z hz =>
    ⟨hWin hz, fun hzD => (hFront hz).2 (hD.interior_eq.symm ▸ hzD)⟩
  change PhysicalEdgeFlux.eligibleProjectedPostLaw (SixFaces.horizontalRoot V) A Q = _
  rw [PhysicalPostProjectedAssembly.eligibleProjectedPostLaw_eq_entrance_map hPyr hD hA hPatch]
  change ((siteFlux B (n+1)).restrict A).map (fun z => dropLast (Q.chart.symm z)) = _
  have hproj : (fun z => dropLast (Q.chart.symm z)) = fun z => r42Horizontal (Q.chart.symm z) := by
    funext z
    ext i
    fin_cases i <;> rfl
  rw [hproj]
  exact serialFlux_projected_marked_graph B Q (n+1) hlam a b₁ b₂ hS hFront


/-- Assemble regular one-sided flux representatives on an actual atlas.
The patch cover and the agreement of the one-sided potential are stated in
unit coordinates. The atlas may be countable and the region unbounded. -/
theorem unitSiteDensity_eq_affine_ray_atlas {ι : Type*} [Countable ι]
    (B : GeneratorBounds t) (Q : OctadicPlacement) (j : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (P : ι → Set (Ambient 3)) (c : ι → Ambient 3) (r : ι → ℝ)
    (L : ι → Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hP : ∀ i, MeasurableSet (P i)) (hDisj : Pairwise (fun i k => Disjoint (P i) (P k)))
    (hr : ∀ i, 0 < r i)
    (hFront : ∀ i, Q.chart '' P i ⊆ frontier (stage B 1 j))
    (hBall : ∀ i, P i ⊆ ball (c i) (r i/4))
    (hPlate : ∀ i y, y ∈ P i → ⟪y - c i,affineFaceNormal (L i)⟫_ℝ = 0)
    (hChart : ∀ i y, y ∈ ball (c i) (r i) →
      (Q.chart y ∈ stage B 1 j ↔ 0 < ⟪y-c i,affineFaceNormal (L i)⟫_ℝ))
    {f : Ambient 3 → ℝ} (hf : 0 ≤ᵐ[(area).restrict (⋃ i, P i)] f)
    (hSlope : ∀ i y, y ∈ P i →
      HasDerivWithinAt (fun s : ℝ => unitSitePotential B Q lam j (y+s • affineFaceNormal (L i)))
        (f y) (Ici 0) 0) :
    unitSiteDensity B Q lam j =ᵐ[(area).restrict (⋃ i, P i)] f := by
  let a := octadicScale Q.exponent
  have ha : 0 < a := octadicScale_pos _
  rw [Measure.restrict_iUnion hDisj hP]
  apply Measure.ae_sum_iff.mpr
  intro i
  let A := Q.chart '' P i
  have hA : MeasurableSet A :=
    Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (hP i)
  have hPre : Q.chart ⁻¹' A = P i := Q.chart.injective.preimage_image _
  have hImgBall : A ⊆ ball (Q.chart (c i)) ((a * r i)/4) := by
    rintro _ ⟨y,hy,rfl⟩
    apply mem_ball.mpr
    change dist (Q.place y) (Q.place (c i)) < _
    rw [Q.dist_place, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (mem_ball.mp (hBall i hy)) ha
  have hHalf (z : Ambient 3) (hz : z ∈ ball (Q.chart (c i)) (a * r i)) :
      z ∈ stage B 1 j ↔ 0 < ⟪z-Q.chart (c i),Q.frame (affineFaceNormal (L i))⟫_ℝ := by
    obtain ⟨y,rfl⟩ := Q.chart.surjective z
    have hy := mem_ball.mp hz
    change dist (Q.place y) (Q.place (c i)) < _ at hy
    rw [Q.dist_place] at hy
    have hy' : y ∈ ball (c i) (r i) := mem_ball.mpr
      ((mul_lt_mul_iff_of_pos_left ha).mp hy)
    rw [placement_signed_height, mul_pos_iff_of_pos_left ha]
    exact hChart i y hy'
  have hf' : 0 ≤ᵐ[(area).restrict (Q.chart ⁻¹' A)] f := by
    rw [hPre]
    exact ae_mono (Measure.restrict_mono (subset_iUnion P i) le_rfl) hf
  have hEq := unitSiteDensity_eq_affine_ray_density B Q j hlam (mul_pos ha (hr i))
    (L i) hHalf hA (hFront i) hImgBall (by rw [hPre]; exact hPlate i) hf'
    (by rw [hPre]; exact hSlope i)
  rwa [hPre] at hEq

end
end ABG4.ActualSerialSiteAffine
