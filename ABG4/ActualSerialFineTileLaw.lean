module

public import ABG4.ActualSerialSiteRimNear
public import ABG4.RellichR42OrientedCore

@[expose] public section

namespace ABG4.ActualSerialFineTileLaw

open ActualSerialSiteAffine ActualSerialSiteNormalization ActualSerialStageDensity
open ActualStageEntropyBalance Filter Function Harmonic MeasureTheory MixedPhaseGeometry Periodic
open PhysicalEdgeFlux PhysicalEdgeStrip PhysicalMixedFineTiles PhysicalMixedLayout
open ActualSerialSiteNearGeometry Metric PhysicalStage Rellich Set SixFaces TaperedGenerator
open scoped ENNReal

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- Exact projected physical exit law of a measurable part of an actual
serial rounded graph with its Euclidean area Jacobian. -/
theorem serialFlux_projected_profile_graph {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (Q : OctadicPlacement) (j : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (P : CapProfile) (hLip : LipschitzWith 1 P.height) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFront : Q.chart '' (r42ProfileGraph P '' S) ⊆ frontier (stage B 1 j)) :
    let G := r42ProfileGraph P
    let A := Q.chart '' (G '' S)
    ((siteFlux B j).restrict A).map (fun z ↦ r42Horizontal (Q.chart.symm z)) =
      (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal
        ((lam*octadicScale Q.exponent^2)*(r42ProfileJacobian P x * unitSiteDensity B Q lam j (G x)))) := by
  intro G A
  let f := fun y ↦ ENNReal.ofReal (unitSiteDensity B Q lam j y)
  let J := fun x ↦ ENNReal.ofReal (r42ProfileJacobian P x)
  let k := ENNReal.ofReal (octadicScale Q.exponent^2*lam)
  have hEmb := measurableEmbedding_r42ProfileGraph P
  have hA : MeasurableSet A := Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (hEmb.measurableSet_image.mpr hS)
  have hPre : Q.chart ⁻¹' A = G '' S := Q.chart.injective.preimage_image _
  have hf : Measurable f :=
    (((measurable_serialStageDensity B j).comp Q.chart.continuous.measurable).div_const _).ennreal_ofReal
  have hJ : Measurable J := (measurable_r42ProfileJacobian P).ennreal_ofReal
  have hπ := r42Horizontal.continuous.measurable
  have hId : r42Horizontal ∘ G = id := funext (fun x ↦ r42TracePoint_horizontal _ _)
  change ((siteFlux B j).restrict A).map (r42Horizontal ∘ Q.chart.symm) = _
  rw [← Measure.map_map hπ Q.chart.symm.continuous.measurable,serialFlux_pullback B Q j hlam hA hFront,
    hPre,r42_profile_area_restrict_eq_map P hLip hS,← r42_map_withDensity_comp _ hEmb.measurable hf,
    Measure.map_smul _ hπ.aemeasurable,Measure.map_map hπ hEmb.measurable,hId,Measure.map_id,
    ← withDensity_mul _ hJ (hf.comp hEmb.measurable),
    ← withDensity_smul _ (hJ.mul (hf.comp hEmb.measurable))]
  congr 1
  funext x
  change k * (J x * f (G x)) = _
  have hJ0 : 0 ≤ r42ProfileJacobian P x := Real.sqrt_nonneg _
  have hk : k = ENNReal.ofReal (lam*octadicScale Q.exponent^2) := by unfold k; rw [mul_comm]
  dsimp only [J,f]
  rw [hk,← ENNReal.ofReal_mul hJ0,← ENNReal.ofReal_mul (mul_nonneg hlam.le (sq_nonneg _))]

private theorem r42Horizontal_eq_dropLast (y : Ambient 3) : r42Horizontal y = dropLast y := by
  ext i
  fin_cases i <;> rfl

private theorem r42ProfileGraph_eq_of_height {P : CapProfile} {y : Ambient 3}
    (hy : P.height (dropLast y) = y 2) : r42ProfileGraph P (dropLast y) = y := by
  rw [r42ProfileGraph,hy,← r42Horizontal_eq_dropLast]
  ext i
  fin_cases i <;>
    norm_num [r42TracePoint,r42Plate,r42Normal,r42Horizontal,cartCoordinates,
      rellichHorizontalPoint,EuclideanSpace.basisFun_apply,EuclideanSpace.single]


/-- The actual serial whole-tile aperture is the graph over the literal
tile union in its marked chart. This includes all graph and tile seams. -/
theorem actual_serial_fineTileAperture_eq_profile_graph {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ) :
    let Q := serialPlacement (taperRoot d) n
    actualFineTileAperture B 1 n =
      Q.chart '' (r42ProfileGraph (profile d) '' completeTiles actualFineTiles) := by
  intro Q
  let s := (tree (taperRoot d) 1).site n
  let P := profile d
  let E := stage B 1 (n+1)
  let S := completeTiles actualFineTiles
  have hXi (x : Ambient 2) (hx : x ∈ S) (i : Fin 2) : |x i| ≤ (Certificate.d:ℝ) := by
    have hxC := fineTiles_subset_projectedCore hx
    apply abs_le.mpr
    fin_cases i
    · exact hxC.1
    · exact hxC.2
  have hB (y : Ambient 3) (hy : y ∈ horizontalPyramid) (hx : dropLast y ∈ S) :
      y ∈ ball 0 (469/1000:ℝ) := by
    have h0 : |y 0| ≤ (Certificate.d:ℝ) := hXi (dropLast y) hx 0
    have h1 : |y 1| ≤ (Certificate.d:ℝ) := hXi (dropLast y) hx 1
    have h := hy 0
    change |y 2| < (1:ℝ)/5 * (1/2-|y 0|) at h
    have h2 : |y 2| ≤ (1:ℝ)/10 := by linarith only [h,abs_nonneg (y 0)]
    have H0 := pow_le_pow_left₀ (abs_nonneg (y 0)) h0 2
    have H1 := pow_le_pow_left₀ (abs_nonneg (y 1)) h1 2
    have H2 := pow_le_pow_left₀ (abs_nonneg (y 2)) h2 2
    rw [sq_abs] at H0 H1 H2
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    have hNum : 2*(Certificate.d:ℝ)^2 + (1/10)^2 < ((469:ℝ)/1000)^2 := by
      norm_num [Certificate.d,Certificate.a,Certificate.w]
    linarith only [H0,H1,H2,hNum]
  have hProj (x : Ambient 2) : dropLast (r42ProfileGraph P x) = x := by
    rw [← r42Horizontal_eq_dropLast,r42ProfileGraph,r42TracePoint_horizontal]
  have hPyr (x : Ambient 2) (hx : x ∈ S) : r42ProfileGraph P x ∈ horizontalPyramid := by
    have hd := profile_height_depth d x
    intro i
    have he : (r42ProfileGraph P x) i.castSucc = x i := congrArg (fun z : Ambient 2 ↦ z i) (hProj x)
    change |r42ProfileGraph P x 2| < (1:ℝ)/5 * (1/2-|r42ProfileGraph P x i.castSucc|)
    rw [he,r42ProfileGraph,r42TracePoint_normal,abs_of_nonpos hd.2]
    have hPrec : 2*epsilon < (1:ℝ)/5 * (1/2-(Certificate.d:ℝ)) := by
      norm_num [epsilon,Certificate.eps,Certificate.d,Certificate.a,Certificate.w]
    linarith only [hd.1,hXi x hx i,hPrec]
  change (siteWindow s ∩ frontier E) ∩
    (fun z ↦ dropLast (Q.chart.symm z)) ⁻¹' S = Q.chart '' (r42ProfileGraph P '' S)
  ext w
  constructor
  · rintro ⟨⟨⟨y,hy,rfl⟩,hFront⟩,hY⟩
    have hS : dropLast y ∈ S := by
      change dropLast (Q.chart.symm (Q.chart y)) ∈ S at hY
      rwa [Q.chart.symm_apply_apply] at hY
    have hHeight := (actual_serial_new_unit_frontier d B n (hB y hy hS)).mp hFront
    rw [r42Horizontal_eq_dropLast] at hHeight
    exact ⟨y,⟨dropLast y,hS,r42ProfileGraph_eq_of_height hHeight.symm⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hY := hPyr x hx
    have hS : dropLast (r42ProfileGraph P x) ∈ S := (hProj x).symm ▸ hx
    have hFront := (actual_serial_new_unit_frontier d B n (hB _ hY hS)).mpr
      (by rw [r42ProfileGraph,r42TracePoint_horizontal,r42TracePoint_normal])
    refine ⟨⟨⟨_,hY,rfl⟩,hFront⟩,?_⟩
    change dropLast (Q.chart.symm (Q.chart (r42ProfileGraph P x))) ∈ S
    rwa [Q.chart.symm_apply_apply]

/-- Actual eligible projected post law on the whole fine-tile aperture.
The physical width squared and common incident slope multiply the true
graph Jacobian and normalized serial surface density. -/
theorem actual_serial_fineTile_eligible_post_law {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    let Q := serialPlacement (taperRoot d) n
    let E := stage B 1 (n+1)
    let S := completeTiles actualFineTiles
    let j := r42ProfileJacobian (profile d)
    let normal := unitSiteDensity B Q lam (n+1) ∘ r42ProfileGraph (profile d)
    eligibleProjectedPostLaw E (actualFineTileAperture B 1 n) Q =
      (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal
        ((lam*octadicScale Q.exponent^2)*(j x*normal x))) := by
  intro Q E S j normal
  let A := actualFineTileAperture B 1 n
  let G := graftStage 1 (positiveProfile B) (tree (taperRoot d) 1).site (n+1)
  have hE := site_open B (n+1)
  have hA := actualFineTileAperture_measurable B 1 n
  have hFront : A ⊆ frontier E := fun _ h ↦ h.1.2
  have hPyr : G ⊆ horizontalPyramid :=
    graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree (taperRoot d) 1).site
      (facetIncidence B 1).inside_root (n+1)
  have hWin : A ⊆ horizontalRootPatch G := by
    intro y hy
    exact ⟨horizontalPyramid_subset_openFootprintWindow
      ((facetIncidence B 1).inside_root n hy.1.1),
      fun h ↦ (hFront hy).2 (hE.interior_eq.symm ▸ h)⟩
  have hEq : A = Q.chart '' (r42ProfileGraph (profile d) '' S) :=
    actual_serial_fineTileAperture_eq_profile_graph d B n
  have hLip : LipschitzWith 1 (profile d).height := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := profileSlope_of_generatorBounds B 1 0 x y
    rw [profileAt,ite_eq_left (highLabel_one 0)] at h
    rw [Real.dist_eq]
    change |(profile d).height x-(profile d).height y| ≤ 1*dist x y
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [Certificate.slope]) dist_nonneg)
  change eligibleProjectedPostLaw (horizontalRoot G) A Q = _
  rw [PhysicalPostProjectedAssembly.eligibleProjectedPostLaw_eq_entrance_map hPyr hE hA hWin]
  change ((siteFlux B (n+1)).restrict A).map (fun z ↦ dropLast (Q.chart.symm z)) = _
  rw [show (fun z ↦ dropLast (Q.chart.symm z)) = fun z ↦ r42Horizontal (Q.chart.symm z) from
    funext (fun z ↦ (r42Horizontal_eq_dropLast _).symm)]
  rw [hEq]
  exact serialFlux_projected_profile_graph B Q (n+1) hlam (profile d) hLip
    (measurableSet_completeTiles _) (hEq ▸ hFront)

/-- The ambient two-dimensional density in the fine-tile law and the
marked phase density in the weighted strict-core comparison are the
same normalized flux with the same Euclidean Jacobian. -/
theorem ae_actual_serial_fineTile_density_eq_marked_core_density
    {T : Phase → ℝ} (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d))
    (n : ℕ) (lam : ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let s := r42MarkedShift
    let F := r42ProfileGraph (profile d)
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘
      rellichHorizontalPoint
    ∀ᵐ p : Phase,
      r42ProfileJacobian (profile d) (r42MarkedHorizontal s p) *
        unitSiteDensity B Q lam (n+1) (F (r42MarkedHorizontal s p)) =
      rellichGraphJacobian P p * r42SerialMarkedDensity d B n lam p := by
  intro Q s F P
  filter_upwards [ae_r42MarkedJacobian (profile d) s] with p hp
  have hF : F (r42MarkedHorizontal s p) =
      r42TranslatedCartesianChart s (p,P p) := by
    rw [r42TranslatedCartesianChart_apply,← r42TracePoint_cartesian]
    change r42TracePoint (rellichHorizontalPoint (s+p)) ((profile d).height (rellichHorizontalPoint (s+p))) =
      r42TracePoint (rellichHorizontalPoint (s+p)) (P p)
    simp only [P,Function.comp_apply,r42TranslatedProfile_height,map_add]
  rw [hp,hF]
  rfl

end

end ABG4.ActualSerialFineTileLaw
