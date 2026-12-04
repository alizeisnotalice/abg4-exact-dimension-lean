module

public import ABG4.Endpoint
public import ABG4.PatchComparison
public import ABG4.FaceCharts
public import Harmonic.MeasureClassDimension

@[expose] public section
namespace ABG4.SixFaces
open Set MeasureTheory Filter Harmonic
open scoped Topology NNReal ENNReal

/-- The ordinary six-face exit law has the prescribed exponent once the six
isolated root restrictions do. Patches may meet: differentiation removes
any need for two-sided boundary Harnack estimates at their joins. -/
theorem boxed_endpoint_of_isolated_roots
    (additions : Face → Set (Ambient 3)) (contained : ∀ f, additions f ⊆ pyramid f)
    (hBox : IsOpen (cube ∪ (⋃ g, additions g))) (hBound : Bornology.IsBounded (cube ∪ (⋃ g, additions g)))
    (hIso : ∀ f, IsOpen (inward f ∪ additions f))
    (finiteIso : ∀ f, ∀ x : Ambient 3, ∀ᵐ γ ∂euclideanWiener 3 x, exitTime (inward f ∪ additions f) γ ≠ ⊤)
    (pole : Ambient 3) (hp : pole ∈ cube ∪ (⋃ g, additions g)) (patch : Face → Set (Ambient 3))
    (meas : ∀ f, MeasurableSet (patch f)) (shared : ∀ f, patch f ⊆ (inward f ∪ additions f)ᶜ)
    (full : ∀ᵐ x ∂harmonicMeasure (cube ∪ (⋃ g, additions g)) pole, x ∈ ⋃ f, patch f)
    (isolated : ∀ f, ∀ᵐ x ∂(harmonicMeasure (inward f ∪ additions f) pole).restrict (patch f),
      Tendsto (localDimensionQuotient ((harmonicMeasure (inward f ∪ additions f) pole).restrict (patch f)) x)
        (𝓝[>] 0) (𝓝 endpoint)) :
    let μ := harmonicMeasure (cube ∪ (⋃ g, additions g)) pole
    μ (frontier (cube ∪ (⋃ g, additions g)))ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint := by
  let D := cube ∪ (⋃ g, additions g)
  let μ := harmonicMeasure D pole
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) pole hBox hBound
  have each (f : Face) : ∀ᵐ x ∂μ.restrict (patch f),
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint) := by
    let U := inward f ∪ additions f
    let ν := harmonicMeasure U pole
    have : IsProbabilityMeasure ν := by
      rw [show ν = firstExitLaw U (euclideanWiener 3 pole) from harmonicMeasure_eq_firstExitLaw _ _]
      exact firstExitLaw_isProbabilityMeasure (hIso f) _ (finiteIso f pole)
    have dom : μ.restrict (patch f) ≤ ν.restrict (patch f) :=
      face_restriction_domination additions contained f hBox (hIso f) (finiteIso f) (meas f) (shared f) pole
    have part := ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
      (Measure.absolutelyContinuous_of_le dom) (isolated f)
    have eqv := ae_localDimensionQuotient_iff_of_absolutelyContinuous
      (μ := μ.restrict (patch f)) (ν := μ) Measure.restrict_le_self.absolutelyContinuous
    filter_upwards [part, eqv] with x h e using (e endpoint).mp h
  have hd := assemble_full_patch_law μ patch meas full each
  let d : ℝ≥0 := ⟨endpoint, by linarith [two_lt_endpoint]⟩
  refine ⟨harmonicMeasure_frontier_compl hBox hp, hd, ?_⟩
  calc
    upperHausdorffDimension μ = (d : ℝ≥0∞) :=
      upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient (NeZero.ne μ) hd
    _ = ENNReal.ofReal (d : ℝ) := by simp

/-- The center-pole exit law of the actual bounded connected cube graft.
Its six patches and exceptional edge lines are determined by the grafts. -/
theorem center_box_endpoint_of_isolated_roots
    (G : Face → Set (Ambient 3)) (hG : ∀ f, G f ⊆ pyramid f)
    (hIso : ∀ f, IsOpen (inward f ∪ G f)) (hconn : ∀ f, IsPreconnected (inward f ∪ G f))
    (isolated : ∀ f, ∀ᵐ x ∂(harmonicMeasure (inward f ∪ G f) 0).restrict (facePatch G f),
      Tendsto (localDimensionQuotient ((harmonicMeasure (inward f ∪ G f) 0).restrict (facePatch G f)) x)
        (𝓝[>] 0) (𝓝 endpoint)) :
    let D := cube ∪ (⋃ f, G f)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint := by
  let D := cube ∪ (⋃ f, G f)
  let μ := harmonicMeasure D 0
  have hd : IsOpen D := isOpen_box G hG hIso
  have hb : Bornology.IsBounded D := isBounded_box G hG
  have hp : (0 : Ambient 3) ∈ D := Or.inl center_mem_cube
  have hf : ∀ᵐ x ∂μ, x ∈ frontier D := by
    refine ae_iff.mpr ?_
    change μ (frontier D)ᶜ = 0
    exact harmonicMeasure_frontier_compl hd hp
  have he : ∀ᵐ x ∂μ, x ∉ edgeLines := by
    refine ae_iff.mpr ?_
    simp only [not_not]
    change μ edgeLines = 0
    exact harmonicMeasure_edges_zero hd hb
  have full : ∀ᵐ x ∂μ, x ∈ ⋃ f, facePatch G f := by
    filter_upwards [hf, he] with x h₁ h₂
    exact (frontier_box_subset_edges_union_patches G hG hIso h₁).resolve_left h₂
  exact ⟨hd, isConnected_box G fun f => isPreconnected_singleFace (hG f) (hconn f), hb, hp,
    boxed_endpoint_of_isolated_roots G hG hd hb hIso (fun f => face_isolated_ae_finite f (G f) (hG f))
      0 hp (facePatch G) (fun f => measurable_facePatch G f (hIso f)) (fun _ => inter_subset_right)
      full isolated⟩

/-- All six grafts are copies of one horizontal root. Its actual aperture
law under the finite Brownian plane experiment determines the exact
dimension of the entire center-pole exit law of the box. -/
theorem center_box_endpoint_of_horizontal_root
    (G : Set (Ambient 3)) (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (hconn : IsPreconnected (horizontalRoot G))
    (h : ∀ᵐ z ∂horizontalRootMeasure G,
      Tendsto (localDimensionQuotient (horizontalRootMeasure G) z) (𝓝[>] 0) (𝓝 endpoint)) :
    let D := cube ∪ (⋃ f, faceChart f ⁻¹' G)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint := by
  let additions (f : Face) := faceChart f ⁻¹' G
  have hpre (f : Face) : faceChart f ⁻¹' horizontalRoot G = inward f ∪ additions f := by
    rw [horizontalRoot, preimage_union, faceChart_preimage_upperHalfSpace]
  have hpyr (f : Face) : additions f ⊆ pyramid f := by
    rw [← faceChart_preimage_horizontalPyramid]
    exact preimage_mono hG
  apply center_box_endpoint_of_isolated_roots additions hpyr
  · intro f
    rw [← hpre]
    exact hU.preimage (faceChart_isometry f).continuous
  · intro f
    rw [← hpre]
    exact hconn.preimage_of_isOpenMap (faceChart_isometry f).injective
      (faceChartEquiv f).toHomeomorph.isOpenMap (fun z _ => faceChart_surjective f z)
  · intro f
    have haccess : faceChart f 0 ∈ upperHalfSpace 2 := by
      rw [faceChart_zero]
      change (0:ℝ) < if (2:Fin 3) = 2 then 1/2 else 0
      norm_num
    let ν := harmonicMeasure (horizontalRoot G) (faceChart f 0)
    have : IsProbabilityMeasure ν := by
      rw [show ν = firstExitLaw (horizontalRoot G) (euclideanWiener 3 (faceChart f 0)) from
        harmonicMeasure_eq_firstExitLaw _ _]
      exact firstExitLaw_isProbabilityMeasure hU _
        (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound _ 2 (horizontalRoot_bounded_below hG))
    have hl := ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
      (horizontalRoot_absolutelyContinuous hG hU (faceChart f 0) haccess) h
    have hh := ae_localDimension_faceChart_preimage f 0 hU (measurable_horizontalRootPatch hU) endpoint hl
    have hpatch : faceChart f ⁻¹' horizontalRootPatch G = facePatch additions f := by
      rw [horizontalRootPatch, faceChart_preimage_rootPatch f (U := horizontalRoot G)
        subset_union_left, hpre]
      rfl
    rwa [hpatch, hpre] at hh

/-- It suffices to verify the mixed cylinders for the actual horizontal
root aperture and the strict inequality for the homogeneous high rate. -/
theorem center_box_endpoint_of_root_cylinders
    (G : Set (Ambient 3)) (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (hconn : IsPreconnected (horizontalRoot G))
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (h : ∀ᵐ z ∂horizontalRootMeasure G, CylinderEstimates (horizontalRootMeasure G) z
      (density endpoint (2*χ₀) χ₀ h₁ χ₁) (2*χ₀) h₁ χ₀ χ₁) :
    let D := cube ∪ (⋃ f, faceChart f ⁻¹' G)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint :=
  center_box_endpoint_of_horizontal_root G hG hU hconn
    (ae_endpoint_of_cylinder_estimates (horizontalRootMeasure G) c₀ c₁ surplus h)

end ABG4.SixFaces
