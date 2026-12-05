module

public import ABG4.ActualSerialSiteAffine
public import ABG4.RellichR42FarArea

@[expose] public section

namespace ABG4.ActualSerialSiteFarAtlas

open ActualSerialSiteAffine ActualSerialSiteNormalization ActualStageEntropyBalance
open Filter Harmonic MeasureTheory Metric MixedPhaseGeometry Periodic PhysicalMixedLayout
open PhysicalStage RoundedGenerator Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The same site center and width with the ambient axes retained, as in
the whole exterior comparison. -/
def axialSitePlacement (t : Ambient 2 → ℝ) (n : ℕ) : OctadicPlacement :=
  ⟨(serialPlacement t n).center, LinearIsometryEquiv.refl ℝ (Ambient 3),
    (serialPlacement t n).exponent⟩

theorem axialSite_chart (t : Ambient 2 → ℝ) (n : ℕ) (y : Ambient 3) :
    (axialSitePlacement t n).chart y =
      r42SiteDilation (serialPlacement t n).center (octadicScale (serialPlacement t n).exponent) y := rfl

theorem axialSite_potential (B : GeneratorBounds t) (n j : ℕ) (lam : ℝ) :
    unitSitePotential B (axialSitePlacement t n) lam j =
      r42PostSitePotential (stage B 1 j) (serialPlacement t n).center
        (octadicScale (serialPlacement t n).exponent) lam := rfl

/-- The axial chart preimage of the literal shared frontier, cut outside
the comparison radius. This is the region covered by the actual far atlas
up to its seam null sets. -/
def axialSiteFarSurface (B : GeneratorBounds t) (n : ℕ) : Set (Ambient 3) :=
  ((axialSitePlacement t n).chart ⁻¹' sharedSurface B n) ∩ {y | (42/100:ℝ) < ‖y‖}

/-- The far cut is the shared frontier of the two literal normalized
serial domains, intersected with the comparison-radius exterior. -/
theorem axialSiteFarSurface_eq_normalized_frontiers (B : GeneratorBounds t) (n : ℕ) :
    let o := (serialPlacement t n).center
    let w := octadicScale (serialPlacement t n).exponent
    axialSiteFarSurface B n =
      (frontier (r42PostSiteDomain (stage B 1 n) o w) ∩
        frontier (r42PostSiteDomain (stage B 1 (n+1)) o w)) ∩
        {y | (42/100:ℝ) < ‖y‖} := by
  intro o w
  let Q := axialSitePlacement t n
  have hFront (j : ℕ) : frontier (r42PostSiteDomain (stage B 1 j) o w) =
      Q.chart ⁻¹' frontier (stage B 1 j) :=
    (Q.chart.preimage_frontier (stage B 1 j)).symm
  rw [hFront n, hFront (n+1), axialSiteFarSurface, sharedSurface, preimage_inter]

private theorem transfer_ae {μ ν : Measure (Ambient 3)} (hEq : μ = ν)
    {p : Ambient 3 → Prop} (h : ∀ᵐ y ∂μ, p y) : ∀ᵐ y ∂ν, p y :=
  hEq ▸ h

/-- The old and new gluing procedures for the actual far atlas produce
the very same RN representatives as the serial whole-plane telescope. -/
theorem actualSerial_far_atlas_densities (B : GeneratorBounds t) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam)
    (P : R42FarAtlas
      (r42PostSiteDomain (stage B 1 n) (serialPlacement t n).center
        (octadicScale (serialPlacement t n).exponent))
      (r42PostSiteDomain (stage B 1 (n+1)) (serialPlacement t n).center
        (octadicScale (serialPlacement t n).exponent)))
    {ν : Measure (Ambient 3)} (F : R42FarFlux P.area ν)
    (hRegion : P.region ⊆ axialSiteFarSurface B n)
    (hSlope : ∀ i y, y ∈ P.patch i →
      HasDerivWithinAt
        (fun s : ℝ => unitSitePotential B (axialSitePlacement t n) lam n
          (y+s • affineFaceNormal (P.frame i))) (F.old y) (Ici 0) 0 ∧
      HasDerivWithinAt
        (fun s : ℝ => unitSitePotential B (axialSitePlacement t n) lam (n+1)
          (y+s • affineFaceNormal (P.frame i))) (F.new y) (Ici 0) 0) :
    unitSiteDensity B (axialSitePlacement t n) lam n =ᵐ[P.area] F.old ∧
      unitSiteDensity B (axialSitePlacement t n) lam (n+1) =ᵐ[P.area] F.new := by
  let Q := axialSitePlacement t n
  have hOldNonneg := F.old_nonneg
  have hNewNonneg : 0 ≤ᵐ[P.area] F.new := by
    filter_upwards [F.old_nonneg,F.compare] with y hy h
    exact hy.trans h.1
  let σ := (area).restrict (⋃ i, P.patch i)
  have hArea : P.area = σ := r42_far_atlas_area_eq_euclideanHausdorff P
  have hOldσ : 0 ≤ᵐ[σ] F.old := transfer_ae hArea hOldNonneg
  have hNewσ : 0 ≤ᵐ[σ] F.new := transfer_ae hArea hNewNonneg
  have hFront (i : ℕ) {y : Ambient 3} (hy : y ∈ P.patch i) :
      Q.chart y ∈ sharedSurface B n :=
    (hRegion (mem_iUnion.mpr ⟨i,hy⟩)).1
  have hBall (i : ℕ) : P.patch i ⊆ ball (P.center i) (P.radius i/4) :=
    fun y hy => (P.patch_geometry i y hy).1
  have hPlate (i : ℕ) (y : Ambient 3) (hy : y ∈ P.patch i) :
      ⟪y-P.center i,affineFaceNormal (P.frame i)⟫_ℝ = 0 := (P.patch_geometry i y hy).2.2
  refine ⟨transfer_ae hArea.symm ?_, transfer_ae hArea.symm ?_⟩
  · refine unitSiteDensity_eq_affine_ray_atlas B Q n hlam P.patch P.center P.radius P.frame
      P.measurable_patch P.disjoint_patch P.pos_radius ?_ hBall hPlate ?_ hOldσ ?_
    · intro i y hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact (hFront i hz).1
    · intro i y hy
      exact P.chart_old i y hy
    · exact fun i y hy => (hSlope i y hy).1
  · refine unitSiteDensity_eq_affine_ray_atlas B Q (n+1) hlam P.patch P.center P.radius P.frame
      P.measurable_patch P.disjoint_patch P.pos_radius ?_ hBall hPlate ?_ hNewσ ?_
    · intro i y hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact (hFront i hz).2
    · intro i y hy
      exact P.chart_new i y hy
    · exact fun i y hy => (hSlope i y hy).2

/-- Far signed entropy and its integrability carry directly from the atlas
to the exact whole far part of the site ledger when the missed seams have
zero normalized Euclidean area. -/
theorem actualSerial_far_entropy_of_atlas (B : GeneratorBounds t) (n : ℕ) (lam : ℝ)
    (σ : Measure (Ambient 3)) (hArea : σ = (area).restrict (axialSiteFarSurface B n))
    {old new : Ambient 3 → ℝ}
    (hOld : unitSiteDensity B (axialSitePlacement t n) lam n =ᵐ[σ] old)
    (hNew : unitSiteDensity B (axialSitePlacement t n) lam (n+1) =ᵐ[σ] new)
    (hInt : Integrable (fun y => fluxEntropy (new y) - fluxEntropy (old y)) σ) :
    let d := fun y => fluxEntropy (unitSiteDensity B (axialSitePlacement t n) lam (n+1) y) -
      fluxEntropy (unitSiteDensity B (axialSitePlacement t n) lam n y)
    IntegrableOn d (axialSiteFarSurface B n) (area) ∧
      (∫ y in axialSiteFarSurface B n, d y ∂(area)) =
        ∫ y, fluxEntropy (new y) - fluxEntropy (old y) ∂σ := by
  intro d
  have hEq : d =ᵐ[σ] fun y => fluxEntropy (new y) - fluxEntropy (old y) := by
    filter_upwards [hOld,hNew] with y ho hn
    dsimp only [d]
    rw [ho, hn]
  have h := hInt.congr hEq.symm
  rw [hArea] at h hEq ⊢
  exact ⟨h,integral_congr_ae hEq⟩


/-- Pulling the shared far set back to the site's marked frame is exactly
the orthogonal preimage of the shared far set in the ambient axes. -/
theorem orientedSiteFarSurface_eq (B : GeneratorBounds t) (n : ℕ) :
    let Q := serialPlacement t n
    (Q.chart ⁻¹' sharedSurface B n) ∩ {y | (42/100:ℝ) < ‖y‖} =
      Q.frame ⁻¹' axialSiteFarSurface B n := by
  intro Q
  ext y
  change (Q.chart y ∈ sharedSurface B n ∧ (42/100:ℝ) < ‖y‖) ↔
    ((axialSitePlacement t n).chart (Q.frame y) ∈ sharedSurface B n ∧ (42/100:ℝ) < ‖Q.frame y‖)
  have hEq : (axialSitePlacement t n).chart (Q.frame y) = Q.chart y := rfl
  rw [hEq, Q.frame.norm_map]

private theorem rotate_restrict_area (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) :
    ((area).restrict (L ⁻¹' S)).map L = (area).restrict S := by
  rw [← Measure.restrict_map L.continuous.measurable hS,
    L.isometry.map_euclideanHausdorffMeasure, L.surjective.range_eq, Measure.restrict_univ]

/-- The signed far integral in the marked frame equals the corresponding
far comparison integral in the ambient axes. The two frames have the
same physical center and width. -/
theorem actualSerial_far_entropy_rotate (B : GeneratorBounds t) (n : ℕ) (lam : ℝ) :
    let Q := serialPlacement t n
    let R := axialSitePlacement t n
    let S := axialSiteFarSurface B n
    let d := fun y => fluxEntropy (unitSiteDensity B R lam (n+1) y) -
      fluxEntropy (unitSiteDensity B R lam n y)
    (IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q lam (n+1) y) -
      fluxEntropy (unitSiteDensity B Q lam n y))
      ((Q.chart ⁻¹' sharedSurface B n) ∩ {y | (42/100:ℝ) < ‖y‖}) (area) ↔
      IntegrableOn d S (area)) ∧
    (∫ y in (Q.chart ⁻¹' sharedSurface B n) ∩ {y | (42/100:ℝ) < ‖y‖},
      fluxEntropy (unitSiteDensity B Q lam (n+1) y) - fluxEntropy (unitSiteDensity B Q lam n y) ∂(area)) =
      ∫ y in S, d y ∂(area) := by
  intro Q R S d
  have hS : MeasurableSet S :=
    ((axialSitePlacement t n).chart.continuous.measurable
      (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet)).inter
      (isOpen_lt continuous_const continuous_norm).measurableSet
  have hE := rotate_restrict_area Q.frame hS
  have hEmb := Q.frame.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hForm (y : Ambient 3) (j : ℕ) :
      unitSiteDensity B Q lam j y = unitSiteDensity B R lam j (Q.frame y) := rfl
  rw [orientedSiteFarSurface_eq B n]
  simp_rw [hForm]
  constructor
  · change Integrable (d ∘ Q.frame) ((area).restrict (Q.frame ⁻¹' S)) ↔
      Integrable d ((area).restrict S)
    rw [← hE]
    exact hEmb.integrable_map_iff.symm
  · change (∫ y in Q.frame ⁻¹' S, d (Q.frame y) ∂(area)) = ∫ y in S, d y ∂(area)
    rw [← hE]
    exact (hEmb.integral_map d).symm

end
end ABG4.ActualSerialSiteFarAtlas
