module

public import ABG4.RellichR42FarDominated
public import ABG4.RellichR42GraphArea

@[expose] public section
namespace ABG4.Periodic

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal MeasureTheory RealInnerProductSpace Topology

noncomputable section

private theorem r42_mem_affineFaceEmbed_range {c x : Space} {L : Space ≃ₗᵢ[ℝ] Space}
    (hx : inner ℝ (x-c) (affineFaceNormal L) = 0) : x ∈ range (affineFaceEmbed c L) := by
  let F := affineFaceChart c L
  have h := affineFaceChart_inner_normal c L (F.symm x)
  change inner ℝ (F (F.symm x)-c) (affineFaceNormal L) = planarHeight (F.symm x) at h
  rw [F.apply_symm_apply, hx] at h
  refine ⟨dropLast (F.symm x), ?_⟩
  change F (planeEmbed (dropLast (F.symm x))) = x
  rw [planeEmbed_dropLast_of_last_zero h.symm, F.apply_symm_apply]

/-- The disjoint atlas area really is the normalized Euclidean Hausdorff
surface measure on the union of its regular shared pieces. -/
theorem r42_far_atlas_area_eq_euclideanHausdorff {A E : Set Space} (P : R42FarAtlas A E) :
    P.area = (μHE[2] : Measure Space).restrict P.region := by
  rw [R42FarAtlas.area, R42FarAtlas.region, Measure.restrict_iUnion P.disjoint_patch P.measurable_patch]
  congr 1
  funext i
  have hSub : P.patch i ⊆ range (affineFaceEmbed (P.center i) (P.frame i)) :=
    fun x hx ↦ r42_mem_affineFaceEmbed_range (P.patch_geometry i x hx).2.2
  rw [r42_affineFaceArea_eq_true_area, Measure.restrict_restrict_of_subset hSub]

/-- Compact sets screened by finitely many affine planes have finite
area for the actual far atlas. In particular the exceptional compact
polyhedral part may use any finite containing family of planes. -/
theorem r42_far_atlas_area_lt_top_of_finite_planes
    {A E : Set Space} (P : R42FarAtlas A E)
    {K : Set Space} (hK : IsCompact K) {I : Type*} [Fintype I]
    (c : I → Space) (L : I → Space ≃ₗᵢ[ℝ] Space)
    (hCover : K ∩ P.region ⊆ ⋃ i, range (affineFaceEmbed (c i) (L i))) :
    P.area K < ⊤ := by
  let μ : Measure Space := μHE[2]
  have hSet : K ∩ P.region ⊆ ⋃ i, K ∩ range (affineFaceEmbed (c i) (L i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
  have hFin (i : I) : μ (K ∩ range (affineFaceEmbed (c i) (L i))) ≠ ⊤ := by
    have h := isFiniteMeasureOnCompacts_affineFaceArea (c i) (L i)
    have hKi : affineFaceArea (c i) (L i) K < ⊤ := hK.measure_lt_top
    rw [r42_affineFaceArea_eq_true_area, Measure.restrict_apply hK.measurableSet] at hKi
    exact hKi.ne
  rw [r42_far_atlas_area_eq_euclideanHausdorff, Measure.restrict_apply hK.measurableSet]
  refine (measure_mono hSet).trans_lt ((measure_iUnion_le _).trans_lt ?_)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun i _ ↦ lt_top_iff_ne_top.mpr (hFin i))

#print axioms r42_far_atlas_area_eq_euclideanHausdorff
#print axioms r42_far_atlas_area_lt_top_of_finite_planes

end

end ABG4.Periodic
