module

public import ABG4.PhysicalMixedFineTiles
public import ABG4.PhysicalRootContinuity
public import ABG4.ConcreteChildSeams
public import ABG4.RellichPhysicalAffineSeams

@[expose] public section
namespace ABG4.PhysicalPostProjectedAssembly
open Set Filter MeasureTheory Harmonic PhysicalStage SixFaces PhysicalEdgeFlux PhysicalMixedLayout
  PhysicalMixedFineTiles Periodic Rellich
open scoped ENNReal

/-- On the physical root aperture the Brownian post-site exit law
projects exactly the planar entrance flux, in the actual site's frame. -/
theorem eligibleProjectedPostLaw_eq_entrance_map {G A : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hD : IsOpen (horizontalRoot G)) (hA : MeasurableSet A)
    (hWin : A ⊆ horizontalRootPatch G) (Q : OctadicPlacement) :
    eligibleProjectedPostLaw (horizontalRoot G) A Q =
      ((planarEntranceMeasure hD).restrict A).map (fun z => dropLast (Q.chart.symm z)) := by
  let D := horizontalRoot G
  let f := rootObservation D
  let g := fun z => dropLast (Q.chart.symm z)
  have hf : Measurable f := measurable_rootObservation hD
  have hg : Measurable g := ((continuous_dropLast 2).comp Q.chart.symm.continuous).measurable
  have hRestrict : (rootExperiment.map f).restrict A = (planarEntranceMeasure hD).restrict A := by
    calc
      _ = (horizontalRootMeasure G).restrict A := by
        rw [horizontalRootMeasure,Measure.restrict_restrict_of_subset hWin]
      _ = _ := by
        ext S hS
        rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
        exact horizontalRootMeasure_apply_eq_planarEntranceMeasure hG hD (hS.inter hA)
          (fun z hz => (hWin hz.2).1)
  change (rootExperiment.restrict (f ⁻¹' A)).map (g ∘ f) = _
  rw [← Measure.map_map hg hf]
  rw [← Measure.restrict_map hf hA,hRestrict]

private theorem measureMap_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : ι → Measure α) :
    (Measure.sum μ).map f = Measure.sum (fun i => (μ i).map f) := by
  ext S hS
  rw [Measure.map_apply hf hS,Measure.sum_apply _ (hf hS),Measure.sum_apply _ hS]
  congr 1
  funext i
  exact (Measure.map_apply hf hS).symm

/-- Put together local projected face laws on disjoint faces. The
possible omitted seams have zero entrance and zero planar area. -/
theorem projected_entrance_of_disjoint_faces {ι : Type*} [Countable ι]
    {D A : Set (Ambient 3)} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ x.ofLp 2)
    (Q : OctadicPlacement) (face : ι → Set (Ambient 3)) (piece : ι → Set (Ambient 2))
    {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFace : ∀ i, MeasurableSet (face i)) (hPiece : ∀ i, MeasurableSet (piece i))
    (hDisjFace : Pairwise (fun i j => Disjoint (face i) (face j)))
    (hDisjPiece : Pairwise (fun i j => Disjoint (piece i) (piece j)))
    (hSub : (⋃ i, face i) ⊆ A) (hSeam : CountableLineCover (A \ ⋃ i, face i))
    (hCover : (⋃ i, piece i) =ᵐ[volume] S)
    (weight : Ambient 2 → ℝ≥0∞)
    (hLocal : ∀ i, ((planarEntranceMeasure hD).restrict (face i)).map
      (fun z => dropLast (Q.chart.symm z)) = (volume.restrict (piece i)).withDensity weight) :
    ((planarEntranceMeasure hD).restrict A).map (fun z => dropLast (Q.chart.symm z)) =
      (volume.restrict S).withDensity weight := by
  let μ := planarEntranceMeasure hD
  let f := fun z => dropLast (Q.chart.symm z)
  let v := (volume : Measure (Ambient 2)).withDensity weight
  have hf : Measurable f := ((continuous_dropLast 2).comp Q.chart.symm.continuous).measurable
  have hNull : μ (A \ ⋃ i, face i) = 0 :=
    planarEntranceMeasure_null_of_lineCover hD hUpper hLower hSeam
  have hAE : A =ᵐ[μ] (⋃ i, face i) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with x hx
    refine ⟨?_,fun hx => hSub hx⟩
    intro hz
    by_contra hn
    exact hx ⟨hz,hn⟩
  have hA : μ.restrict A = Measure.sum (fun i => μ.restrict (face i)) := by
    rw [Measure.restrict_congr_set hAE,Measure.restrict_iUnion hDisjFace hFace]
  have hP : v.restrict S = Measure.sum (fun i => v.restrict (piece i)) := by
    have h := (withDensity_absolutelyContinuous (volume : Measure (Ambient 2)) weight) hCover.symm
    rw [Measure.restrict_congr_set h,Measure.restrict_iUnion hDisjPiece hPiece]
  rw [hA,measureMap_sum hf,← restrict_withDensity hS,show
    (volume.withDensity weight).restrict S = _ from hP]
  congr 1
  funext i
  rw [restrict_withDensity (hPiece i)]
  exact hLocal i

private theorem oneDimensional_seam_lineCover (S : AffineSeam (Ambient 3))
    (hDim : Module.finrank ℝ S.direction = 1) : CountableLineCover S.carrier := by
  have hNe : S.direction ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hDim
    exact (by omega : False)
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hDim hw hw0
  apply (CountableLineCover.line S.base (S.base+w)).mono
  intro x hx
  rw [mem_seamLine_iff,add_sub_cancel_left,← he]
  exact hx

/-- Every seam from distinct affine marks on the freshly installed actual
site has zero planar entrance flux, even for rotated placements. -/
theorem post_site_profile_seams_null {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let T := tree tapered p
    let s := T.site n
    let post := fluidStage p (positiveProfile B) T.site (n+1)
    let P := profileAt p (positiveProfile B) s.generation
    let hPost : IsOpen post := fluidStage_open _ _ _ _
    planarEntranceMeasure hPost
      (s.placement.chart '' ⋃ k : CapProfilePhysicalSeamIndex P,
        (capProfilePhysicalSeam P k).carrier) = 0 := by
  dsimp only
  let T := tree tapered p
  let s := T.site n
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  let P := profileAt p (positiveProfile B) s.generation
  let hPost : IsOpen post := fluidStage_open _ _ _ _
  have hG := graftStage_subset_horizontalPyramid p (positiveProfile B) T.site
    (facetIncidence B p).inside_root (n+1)
  have hBelow : ∀ x ∈ post, -(1/10:ℝ) ≤ x.ofLp 2 := horizontalRoot_bounded_below hG
  have h := CountableLineCover.iUnion (A := fun k : CapProfilePhysicalSeamIndex P =>
    (capProfilePhysicalSeam P k).carrier) (fun k => oneDimensional_seam_lineCover
      (capProfilePhysicalSeam P k) (finrank_capProfilePhysicalSeam P k))
  exact planarEntranceMeasure_null_of_lineCover hPost subset_union_left hBelow
    (h.image (chartAffine s.placement))

end ABG4.PhysicalPostProjectedAssembly
