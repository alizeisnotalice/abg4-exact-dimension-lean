module

public import ABG4.PhysicalMixedPreGroup
public import ABG4.WidthAgeFlux
public import Harmonic.AffineFaceFlux

@[expose] public section
namespace ABG4.PhysicalGroupFluxLaw
open Set Filter Metric MeasureTheory Harmonic PhysicalStage WidthAgeGeometry WidthAgeFlux
  PhysicalCoarseAge SixFaces PhysicalMixedPreGroup PhysicalMixedLayout
open scoped ENNReal InnerProductSpace RealInnerProductSpace

theorem measurableSet_oldPlaneHit (Q : OctadicPlacement) {S : Set (Ambient 2)}
    (hS : MeasurableSet S) : MeasurableSet (oldPlaneHit Q S) := by
  have hHeight := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp Q.chart.symm.continuous
  exact (hHeight.measurable (measurableSet_singleton 0)).inter
    (((continuous_dropLast 2).comp Q.chart.symm.continuous).measurable hS)

theorem oldPlaneLaw_apply {pre : Set (Ambient 3)} (hPre : IsOpen pre)
    (Q : OctadicPlacement) {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    oldPlaneLaw pre Q S = rootExperiment (rootObservation pre ⁻¹' oldPlaneHit Q S) := by
  have h := measurable_projectedHit hPre Q
  rw [oldPlaneLaw, Measure.map_apply h hS, Measure.restrict_apply (h hS)]
  congr 1
  ext w
  change (projectedHit pre Q w ∈ S ∧
      ((Q.chart.symm (rootObservation pre w)).ofLp 2 = 0 ∧ projectedHit pre Q w ∈ univ)) ↔
      ((Q.chart.symm (rootObservation pre w)).ofLp 2 = 0 ∧ projectedHit pre Q w ∈ S)
  simp [and_comm]

/-- The finite root experiment is dominated by the full planar entrance
on every measurable old-plane test, including tests beyond the footprint. -/
theorem oldPlaneLaw_le_planarEntrance {D : Set (Ambient 3)} (hD : IsOpen D)
    {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ y.ofLp 2)
    (Q : OctadicPlacement) {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    oldPlaneLaw D Q S ≤ planarEntranceMeasure hD (oldPlaneHit Q S) := by
  have h := measurableSet_oldPlaneHit Q hS
  rw [oldPlaneLaw_apply hD Q hS,rootObservation_marginal hD hLower h,
    planarEntranceMeasure_apply hD h]
  exact lintegral_mono' Measure.restrict_le_self (by rfl)

private theorem planeEmbed_zero (x : Ambient 2) : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
private theorem planeEmbed_one (x : Ambient 2) : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
private theorem planeEmbed_two (x : Ambient 2) : (planeEmbed x).ofLp 2 = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

private theorem planeEmbed_smul (t : ℝ) (x : Ambient 2) :
    planeEmbed (t • x) = t • planeEmbed x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change (planeEmbed (t • x)).ofLp 0 = t*(planeEmbed x).ofLp 0
    rw [planeEmbed_zero,planeEmbed_zero]
    rfl
  · change (planeEmbed (t • x)).ofLp 1 = t*(planeEmbed x).ofLp 1
    rw [planeEmbed_one,planeEmbed_one]
    rfl
  · change (planeEmbed (t • x)).ofLp 2 = t*(planeEmbed x).ofLp 2
    rw [planeEmbed_two,planeEmbed_two,mul_zero]

private theorem dropLast_planeEmbed (x : Ambient 2) : dropLast (planeEmbed x) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · exact planeEmbed_zero x
  · exact planeEmbed_one x

private theorem planeEmbed_dropLast_of_zero {x : Ambient 3} (hx : x.ofLp 2 = 0) :
    planeEmbed (dropLast x) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (planeEmbed (dropLast x)).ofLp 2 = x.ofLp 2
    rw [planeEmbed_two,hx]

/-- The physical old-plane hit set is the chart image of its planar test. -/
theorem oldPlaneHit_eq_image (Q : OctadicPlacement) (S : Set (Ambient 2)) :
    oldPlaneHit Q S = (fun x : Ambient 2 => Q.chart (planeEmbed x)) '' S := by
  ext z
  constructor
  · intro hz
    refine ⟨dropLast (Q.chart.symm z),hz.2,?_⟩
    change Q.chart (planeEmbed (dropLast (Q.chart.symm z))) = z
    rw [planeEmbed_dropLast_of_zero hz.1,Q.chart.apply_symm_apply]
  · rintro ⟨x,hx,rfl⟩
    change (Q.chart.symm (Q.chart (planeEmbed x))).ofLp 2 = 0 ∧
      dropLast (Q.chart.symm (Q.chart (planeEmbed x))) ∈ S
    rw [Q.chart.symm_apply_apply,planeEmbed_two,dropLast_planeEmbed]
    exact ⟨rfl,hx⟩

/-- Static starting points outside the root aperture contribute zero on
an old-plane test contained in the open horizontal footprint. -/
theorem oldPlaneLaw_eq_planarEntrance_of_subset_footprint {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hD : IsOpen (horizontalRoot G)) (Q : OctadicPlacement)
    {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hWin : oldPlaneHit Q S ⊆ openFootprintWindow) :
    oldPlaneLaw (horizontalRoot G) Q S = planarEntranceMeasure hD (oldPlaneHit Q S) := by
  have hA := measurableSet_oldPlaneHit Q hS
  rw [oldPlaneLaw_apply hD Q hS,rootObservation_marginal hD (horizontalRoot_bounded_below hG) hA,
    planarEntranceMeasure_apply hD hA]
  symm
  refine root_entrance_localization volume planeEmbed rootFootprint measurableSet_rootFootprint
    (horizontalRoot G) hD _ hA (fun x hx => ⟨planeEmbed_outside_horizontalRoot hG hx,?_⟩)
  intro hHit
  apply hx
  intro i _
  have hW := hWin hHit i
  change |(Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 i.castSucc)| < 1/2 at hW
  rw [Fin.snoc_castSucc] at hW
  exact abs_le.mp hW.le

/-- A strict chart square lies inside the root experiment's exact aperture
at every actual site, irrespective of the orientation of its old plane. -/
theorem actual_oldPlaneHit_square_subset_footprint {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) {r : ℝ} (hr : r < 1/2) :
    let Q := ((tree tapered p).site n).placement
    oldPlaneHit Q (square r) ⊆ openFootprintWindow := by
  dsimp only
  rw [oldPlaneHit_eq_image]
  rintro z ⟨x,hx,rfl⟩
  have hY : planeEmbed x ∈ horizontalPyramid := by
    intro i
    change |(planeEmbed x).ofLp 2| < (1/5)*(1/2-|(planeEmbed x).ofLp i.castSucc|)
    rw [planeEmbed_two,abs_zero]
    change 0 < (1/5)*(1/2-|Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 i.castSucc|)
    rw [Fin.snoc_castSucc]
    exact mul_pos (by norm_num) (sub_pos.mpr ((hx i).trans_lt hr))
  have hP : ((tree tapered p).site n).placement.chart (planeEmbed x) ∈ horizontalPyramid :=
    (facetIncidence B p).inside_root n ⟨_,hY,rfl⟩
  intro i
  have hh := hP i
  have hz := abs_nonneg ((((tree tapered p).site n).placement.chart (planeEmbed x)).ofLp 2)
  change |(((tree tapered p).site n).placement.chart (planeEmbed x)).ofLp i.castSucc| < 1/2
  linarith only [hh,hz]

private noncomputable def scaledFace (Q : OctadicPlacement) (x : Ambient 2) : Ambient 3 :=
  Q.chart (planeEmbed x)

private theorem scaledFace_continuous (Q : OctadicPlacement) : Continuous (scaledFace Q) :=
  Q.chart.continuous.comp (continuous_planeEmbed 2)

private theorem scaledFace_preimage (Q : OctadicPlacement) (S : Set (Ambient 2)) :
    scaledFace Q ⁻¹' oldPlaneHit Q S = S := by
  ext x
  change ((Q.chart.symm (Q.chart (planeEmbed x))).ofLp 2 = 0 ∧
    dropLast (Q.chart.symm (Q.chart (planeEmbed x))) ∈ S) ↔ _
  rw [Q.chart.symm_apply_apply,planeEmbed_two,dropLast_planeEmbed]
  exact ⟨And.right, fun hx => ⟨rfl,hx⟩⟩

private theorem affineFaceArea_eq_scaled (Q : OctadicPlacement) :
    affineFaceArea Q.center Q.frame =
      ENNReal.ofReal (octadicScale Q.exponent^2) •
        (volume : Measure (Ambient 2)).map (scaledFace Q) := by
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  let F := affineFaceEmbed Q.center Q.frame
  have hF : Continuous F := (affineFaceChart Q.center Q.frame).continuous.comp (continuous_planeEmbed 2)
  have hScale : scaledFace Q = F ∘ (t • ·) := by
    funext x
    change Q.place (planeEmbed x) = Q.center+Q.frame (planeEmbed (t • x))
    rw [OctadicPlacement.place,planeEmbed_smul,Q.frame.map_smul]
  have hMap : (volume : Measure (Ambient 2)).map (t • ·) =
      (ENNReal.ofReal (t^2))⁻¹ • (volume : Measure (Ambient 2)) := by
    rw [Measure.map_addHaar_smul (volume : Measure (Ambient 2)) ht.ne',
      finrank_euclideanSpace_fin, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hScale,← Measure.map_map hF.measurable (measurable_const_smul t),hMap,
    Measure.map_smul _ hF.measurable.aemeasurable,smul_smul]
  change _ = (ENNReal.ofReal (t^2)* (ENNReal.ofReal (t^2))⁻¹) •
    (volume : Measure (Ambient 2)).map F
  rw [ENNReal.mul_inv_cancel (by simp [ht.ne']) ENNReal.ofReal_ne_top,one_smul]
  rfl

/-- The affine Green derivative transforms to chart coordinates with the
physical squared width. The formula applies to arbitrary measurable
plane tests, without imposing a fixed orientation on the site. -/
theorem affineFaceDerivativeMeasure_oldPlaneHit (Q : OctadicPlacement)
    {g : Ambient 3 → ℝ} (hg : ContDiff ℝ 2 g) {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    affineFaceDerivativeMeasure Q.center Q.frame g (oldPlaneHit Q S) =
      ENNReal.ofReal (octadicScale Q.exponent^2) *
        ∫⁻ x in S, ENNReal.ofReal (fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame)) := by
  let a : Ambient 3 → ℝ≥0∞ := fun z => ENNReal.ofReal (fderiv ℝ g z (affineFaceNormal Q.frame))
  have ha : Measurable a := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous.measurable.ennreal_ofReal
  have hA := measurableSet_oldPlaneHit Q hS
  rw [affineFaceDerivativeMeasure,affineFaceArea_eq_scaled,withDensity_apply _ hA,
    Measure.restrict_smul,lintegral_smul_measure]
  change _ * (∫⁻ z in oldPlaneHit Q S, a z ∂volume.map (scaledFace Q)) = _
  rw [Measure.restrict_map (scaledFace_continuous Q).measurable hA,
    lintegral_map ha (scaledFace_continuous Q).measurable,scaledFace_preimage]
  rfl

/-- An actual affine flat chart and its positive-side continuation give
the weighted chart density as a domination for the finite root experiment. -/
theorem oldPlaneLaw_le_of_affine_continuation {D V : Set (Ambient 3)} (hD : IsOpen D)
    (hV : IsOpen V) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (Q : OctadicPlacement)
    (hHalf : ∀ z ∈ V, z ∈ D ↔ 0 < inner ℝ (z-Q.center) (affineFaceNormal Q.frame))
    {g : Ambient 3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hAgree : EqOn g (planarFluxPotential D)
      (V ∩ {z | 0 ≤ inner ℝ (z-Q.center) (affineFaceNormal Q.frame)}))
    {S : Set (Ambient 2)} (hS : MeasurableSet S) (hSV : oldPlaneHit Q S ⊆ V) :
    oldPlaneLaw D Q S ≤ ENNReal.ofReal (octadicScale Q.exponent^2) *
      ∫⁻ x in S, ENNReal.ofReal (fderiv ℝ g (Q.chart (planeEmbed x)) (affineFaceNormal Q.frame)) := by
  have hEq := planarEntranceMeasure_restrict_affineFace_eq Q.center Q.frame hD hV hUpper
    hLower hHalf hg hAgree
  have hA := measurableSet_oldPlaneHit Q hS
  have hTest := congrArg (fun μ : Measure (Ambient 3) => μ (oldPlaneHit Q S)) hEq
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,inter_eq_left.mpr hSV] at hTest
  exact (oldPlaneLaw_le_planarEntrance hD hLower Q hS).trans_eq
    (hTest.trans (affineFaceDerivativeMeasure_oldPlaneHit Q hg hS))

/-- Width zero begins before any install. The old-plane law is the actual
unit-square entrance law, so padding uses an upper bound on its mass. -/
theorem preGroup_oldPlaneLaw_zero {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    oldPlaneLaw (preGroupFluid B p 0) OctadicPlacement.unit = rootStartingLaw := by
  have hU : preGroupFluid B p 0 = upperHalfSpace 2 := by
    change horizontalRoot (preGroupGraft B p 0) = _
    unfold preGroupGraft
    rw [show widthStart (PhysicalMixedLayout.layout (RoundedGenerator.roundedNodeHeight tapered) p) 0 = 0
      by simp [widthStart]]
    exact fluidStage_zero _ _ _
  have hMap : rootExperiment.map (rootObservation (upperHalfSpace 2)) = rootStartingLaw.map planeEmbed := by
    ext A hA
    rw [Measure.map_apply (measurable_rootObservation (isOpen_upperHalfSpace 2)) hA,
      Measure.map_apply (continuous_planeEmbed 2).measurable hA,
      rootObservation_marginal (isOpen_upperHalfSpace 2)
        (fun y hy => (show 0 < y.ofLp 2 from hy).le) hA,
      ← lintegral_indicator_one ((continuous_planeEmbed 2).measurable hA)]
    refine lintegral_congr fun x => ?_
    have hn : planeEmbed x ∉ upperHalfSpace 2 := by
      change ¬ 0 < (planeEmbed x).ofLp 2
      rw [planeEmbed_two]
      exact lt_irrefl 0
    rw [harmonicMeasure_of_notMem (isOpen_upperHalfSpace 2) hn, Measure.dirac_apply' _ hA]
    rfl
  rw [hU]
  ext S hS
  have hA := measurableSet_oldPlaneHit OctadicPlacement.unit hS
  rw [oldPlaneLaw_apply (isOpen_upperHalfSpace 2) _ hS,
    ← Measure.map_apply (measurable_rootObservation (isOpen_upperHalfSpace 2)) hA,
    hMap, Measure.map_apply (continuous_planeEmbed 2).measurable hA]
  have hE : (planeEmbed : Ambient 2 → Ambient 3) = scaledFace OctadicPlacement.unit := by
    funext x
    exact (OctadicPlacement.unit_chart_apply _).symm
  rw [hE,scaledFace_preimage]

end ABG4.PhysicalGroupFluxLaw
