module

public import ABG4.ActualSerialSiteMass

@[expose] public section

namespace ABG4.ActualSerialSiteNormalization

open ActualSerialStageDensity ActualSerialSiteMass ActualStageEntropyBalance Harmonic MeasureTheory
open MixedPhaseGeometry OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set
open scoped ENNReal NNReal Pointwise

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The actual serial site's oriented unit coordinates. -/
def serialPlacement (t : Ambient 2 → ℝ) (n : ℕ) : OctadicPlacement :=
  ((tree t 1).site n).placement

/-- Exact Euclidean surface area under any of the actual oriented placements. -/
theorem placement_area_image (Q : OctadicPlacement) (S : Set (Ambient 3)) :
    (area) (Q.chart '' S) = ENNReal.ofReal (octadicScale Q.exponent ^ 2) * (area) S := by
  let a := octadicScale Q.exponent
  have ha : 0 < a := octadicScale_pos _
  have hImage : Q.chart '' S = (Q.center + ·) '' (a • (Q.frame '' S)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a • Q.frame x, ⟨Q.frame x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hImage, (isometry_add_left Q.center).euclideanHausdorffMeasure_image,
    Measure.euclideanHausdorffMeasure_smul₀ _ ha.ne', Q.frame.isometry.euclideanHausdorffMeasure_image]
  change (‖a‖₊ : ℝ≥0∞)^2 * (area) S = ENNReal.ofReal (a^2) * (area) S
  have hNorm : (‖a‖₊ : ℝ≥0∞) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖a‖ = ENNReal.ofReal a
    rw [Real.norm_eq_abs, abs_of_pos ha]
  rw [hNorm, ENNReal.ofReal_pow ha.le]

/-- Pull the physical area on a measurable patch back into its unit chart. -/
theorem placement_area_pullback (Q : OctadicPlacement) {A : Set (Ambient 3)}
    (_hA : MeasurableSet A) :
    ((area).restrict A).map Q.chart.symm =
      ENNReal.ofReal (octadicScale Q.exponent ^ 2) • (area).restrict (Q.chart ⁻¹' A) := by
  ext S hS
  rw [Measure.map_apply Q.chart.symm.continuous.measurable hS,
    Measure.restrict_apply (Q.chart.symm.continuous.measurable hS), smul_apply,
    Measure.restrict_apply hS]
  have hImage : Q.chart.symm ⁻¹' S ∩ A = Q.chart '' (S ∩ Q.chart ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨hz, hza⟩
      exact ⟨Q.chart.symm z, ⟨hz, by simpa using hza⟩, Q.chart.apply_symm_apply z⟩
    · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
      exact ⟨by simpa using hy, hyA⟩
  rw [hImage, placement_area_image]
  rfl

theorem integrableOn_placement_iff (Q : OctadicPlacement) {A : Set (Ambient 3)}
    (hA : MeasurableSet A) (f : Ambient 3 → ℝ) :
    IntegrableOn (f ∘ Q.chart.symm) A (area) ↔
      IntegrableOn f (Q.chart ⁻¹' A) (area) := by
  change Integrable (f ∘ Q.chart.symm) ((area).restrict A) ↔
    Integrable f ((area).restrict (Q.chart ⁻¹' A))
  have hTransport : Integrable (f ∘ Q.chart.symm) ((area).restrict A) ↔
      Integrable f (((area).restrict A).map Q.chart.symm) :=
    Q.chart.toMeasurableEquiv.symm.measurableEmbedding.integrable_map_iff.symm
  rw [hTransport, placement_area_pullback Q hA, integrable_smul_measure]
  · exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (octadicScale_pos _))).ne'
  · exact ENNReal.ofReal_ne_top

theorem integral_placement (Q : OctadicPlacement) {A : Set (Ambient 3)}
    (hA : MeasurableSet A) (f : Ambient 3 → ℝ) :
    (∫ z in A, f (Q.chart.symm z) ∂(area)) =
      octadicScale Q.exponent ^ 2 * (∫ y in Q.chart ⁻¹' A, f y ∂(area)) := by
  have hTransport : (∫ z in A, f (Q.chart.symm z) ∂(area)) =
      ∫ y, f y ∂(((area).restrict A).map Q.chart.symm) :=
    (Q.chart.toMeasurableEquiv.symm.measurableEmbedding.integral_map f).symm
  rw [hTransport, placement_area_pullback Q hA, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- The actual serial density in unit slope and unit site length. The stage
index is independent of the placement index, for the old and new laws. -/
def unitSiteDensity (B : GeneratorBounds t) (Q : OctadicPlacement) (lam : ℝ)
    (j : ℕ) (y : Ambient 3) : ℝ :=
  serialStageDensity B j (Q.chart y) / lam

private theorem unitSiteDensity_physical (B : GeneratorBounds t) (Q : OctadicPlacement)
    {lam : ℝ} (hlam : 0 < lam) (j : ℕ) (z : Ambient 3) :
    lam * unitSiteDensity B Q lam j (Q.chart.symm z) = serialStageDensity B j z := by
  rw [unitSiteDensity, Q.chart.apply_symm_apply]
  field_simp [hlam.ne']

private theorem integral_density_eq (B : GeneratorBounds t) (Q : OctadicPlacement)
    {lam : ℝ} (hlam : 0 < lam) (j : ℕ) {A : Set (Ambient 3)} (hA : MeasurableSet A) :
    (∫ z in A, serialStageDensity B j z ∂(area)) =
      octadicScale Q.exponent ^ 2 * lam * ∫ y in Q.chart ⁻¹' A, unitSiteDensity B Q lam j y ∂(area) := by
  simp_rw [← unitSiteDensity_physical B Q hlam j]
  rw [integral_const_mul, integral_placement Q hA]
  ring

/-- The actual entrance mass of a frontier patch is the integral of the
unit-chart density with the physical area and amplitude factor. -/
theorem serialFlux_real_eq_unitSiteDensity_integral (B : GeneratorBounds t)
    (Q : OctadicPlacement) (j : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set (Ambient 3)} (hA : MeasurableSet A) (hFront : A ⊆ frontier (stage B 1 j)) :
    (siteFlux B j).real A =
      octadicScale Q.exponent ^ 2 * lam * ∫ y in Q.chart ⁻¹' A, unitSiteDensity B Q lam j y ∂(area) := by
  have hRestrict : (siteArea B j).restrict A = (area).restrict A := by
    rw [siteArea, Measure.restrict_restrict hA, inter_eq_left.mpr hFront]
  have hIntegral : (siteFlux B j).real A = ∫ z in A, serialStageDensity B j z ∂(area) := by
    rw [measureReal_def, siteFlux_eq_withDensity_serialStageDensity, withDensity_apply _ hA]
    change (∫⁻ z, ENNReal.ofReal (serialStageDensity B j z) ∂(siteArea B j).restrict A).toReal = _
    rw [hRestrict]
    have hNonneg : 0 ≤ᵐ[(area).restrict A] serialStageDensity B j :=
      ae_of_all _ (fun _ => ENNReal.toReal_nonneg)
    exact (integral_eq_lintegral_of_nonneg_ae hNonneg
      (measurable_serialStageDensity B j).aestronglyMeasurable).symm
  rw [hIntegral, integral_density_eq B Q hlam j hA]

private theorem integral_signed_density_eq (B : GeneratorBounds t) (Q : OctadicPlacement)
    {lam : ℝ} (hlam : 0 < lam) (j : ℕ) {A : Set (Ambient 3)} (hA : MeasurableSet A) :
    (∫ z in A, serialStageDensity B (j+1) z - serialStageDensity B j z ∂(area)) =
      octadicScale Q.exponent ^ 2 * lam *
        ∫ y in Q.chart ⁻¹' A, unitSiteDensity B Q lam (j+1) y - unitSiteDensity B Q lam j y ∂(area) := by
  simp_rw [← unitSiteDensity_physical B Q hlam, ← mul_sub]
  rw [integral_const_mul, integral_placement Q hA
    (fun y => unitSiteDensity B Q lam (j+1) y - unitSiteDensity B Q lam j y)]
  ring

/-- The changed-patch and entire shared-surface mass balance remains exact
in one oriented chart with one common incident slope. -/
theorem unitSiteDensity_mass_balance (B : GeneratorBounds t) (n : ℕ)
    (Q : OctadicPlacement) {lam : ℝ} (hlam : 0 < lam) :
    let q := unitSiteDensity B Q lam n
    let q' := unitSiteDensity B Q lam (n+1)
    let O := Q.chart ⁻¹' removedSurface B n
    let N := Q.chart ⁻¹' replacementSurface B n
    let C := Q.chart ⁻¹' sharedSurface B n
    IntegrableOn q O (area) ∧ IntegrableOn q' N (area) ∧
      IntegrableOn (fun y => q' y - q y) C (area) ∧
      (∫ y in O, q y ∂(area)) - (∫ y in N, q' y ∂(area)) = ∫ y in C, q' y - q y ∂(area) := by
  let O := removedSurface B n
  let N := replacementSurface B n
  let C := sharedSurface B n
  have hO : MeasurableSet O := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hN : MeasurableSet N := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hC : MeasurableSet C := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  obtain ⟨hOld, hNew, hShared, hMass⟩ := serialSiteDensity_mass_balance B n
  have hOld' : IntegrableOn (unitSiteDensity B Q lam n) (Q.chart ⁻¹' O) (area) := by
    apply (integrableOn_placement_iff Q hO _).mp
    have h := hOld.const_mul lam⁻¹
    simpa only [IntegrableOn, Function.comp_def, unitSiteDensity, Q.chart.apply_symm_apply, div_eq_inv_mul] using h
  have hNew' : IntegrableOn (unitSiteDensity B Q lam (n+1)) (Q.chart ⁻¹' N) (area) := by
    apply (integrableOn_placement_iff Q hN _).mp
    have h := hNew.const_mul lam⁻¹
    simpa only [IntegrableOn, Function.comp_def, unitSiteDensity, Q.chart.apply_symm_apply, div_eq_inv_mul] using h
  have hShared' : IntegrableOn (fun y => unitSiteDensity B Q lam (n+1) y - unitSiteDensity B Q lam n y)
      (Q.chart ⁻¹' C) (area) := by
    apply (integrableOn_placement_iff Q hC _).mp
    have h := hShared.const_mul lam⁻¹
    simpa only [IntegrableOn, Function.comp_def, unitSiteDensity, Q.chart.apply_symm_apply, div_eq_inv_mul,
      ← mul_sub] using h
  refine ⟨hOld', hNew', hShared', ?_⟩
  rw [integral_density_eq B Q hlam n hO, integral_density_eq B Q hlam (n+1) hN,
    integral_signed_density_eq B Q hlam n hC, ← mul_sub] at hMass
  exact mul_left_cancel₀ (mul_pos (sq_pos_of_pos (octadicScale_pos _)) hlam).ne' hMass

/-- The literal normalized signed entropy with all three physical supports
pulled back to the same unit-site chart. -/
def unitSiteEntropyIncrement (B : GeneratorBounds t) (n : ℕ) (Q : OctadicPlacement) (lam : ℝ) : ℝ :=
  (∫ y in Q.chart ⁻¹' sharedSurface B n,
    fluxEntropy (unitSiteDensity B Q lam (n+1) y) - fluxEntropy (unitSiteDensity B Q lam n y) ∂(area)) +
  (∫ y in Q.chart ⁻¹' replacementSurface B n, fluxEntropy (unitSiteDensity B Q lam (n+1) y) ∂(area)) -
  (∫ y in Q.chart ⁻¹' removedSurface B n, fluxEntropy (unitSiteDensity B Q lam n y) ∂(area))

/-- Exact restoration of physical units. The site length squared is the
surface Jacobian. The shared gain and the two changed fluxes cancel the
logarithm of the incident amplitude. -/
theorem actualSiteIncrement_eq_unitSiteEntropyIncrement (B : GeneratorBounds t)
    (F : SiteDensities B) (hDensity : F.density = serialStageDensity B) (n : ℕ)
    (Q : OctadicPlacement) {lam : ℝ} (hlam : 0 < lam)
    (hOld : IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q lam n y))
      (Q.chart ⁻¹' removedSurface B n) (area))
    (hNew : IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q lam (n+1) y))
      (Q.chart ⁻¹' replacementSurface B n) (area))
    (hShared : IntegrableOn (fun y =>
      fluxEntropy (unitSiteDensity B Q lam (n+1) y) - fluxEntropy (unitSiteDensity B Q lam n y))
      (Q.chart ⁻¹' sharedSurface B n) (area)) :
    actualSiteIncrement B F n = octadicScale Q.exponent ^ 2 * lam *
      unitSiteEntropyIncrement B n Q lam := by
  let q := unitSiteDensity B Q lam n
  let q' := unitSiteDensity B Q lam (n+1)
  let O := removedSurface B n
  let N := replacementSurface B n
  let C := sharedSurface B n
  have hO : MeasurableSet O := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hN : MeasurableSet N := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hC : MeasurableSet C := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  obtain ⟨hMassO,hMassN,hMassC,hBal⟩ := unitSiteDensity_mass_balance B n Q hlam
  have hCancel := signedFluxEntropy_rescale_cancel _ _ _ hlam hMassC hShared hMassO hOld hMassN hNew hBal
  unfold actualSiteIncrement sharedChange unitSiteEntropyIncrement
  simp_rw [hDensity, ← unitSiteDensity_physical B Q hlam]
  rw [integral_placement Q hC (fun y => fluxEntropy (lam * q' y) - fluxEntropy (lam * q y)),
    integral_placement Q hN (fun y => fluxEntropy (lam * q' y)),
    integral_placement Q hO (fun y => fluxEntropy (lam * q y))]
  rw [← mul_add, ← mul_sub, hCancel, mul_assoc]


private theorem integrable_scaled_entropy {σ : Measure (Ambient 3)} {q : Ambient 3 → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hMass : Integrable q σ)
    (hEntropy : Integrable (fun y => fluxEntropy (q y)) σ) :
    Integrable (fun y => fluxEntropy (lam * q y)) σ := by
  refine ((hEntropy.const_mul lam).add (hMass.const_mul (lam * Real.log lam))).congr ?_
  exact ae_of_all _ fun y => (fluxEntropy_rescale hlam (q y)).symm

/-- Integrability of the normalized ledger gives all physical integrability
requirements for the signed telescope. The signed mass gain controls the
extra linear term on the unbounded shared surface. -/
theorem serialSiteEntropy_integrable_of_unitSite (B : GeneratorBounds t) (n : ℕ)
    (Q : OctadicPlacement) {lam : ℝ} (hlam : 0 < lam)
    (hOld : IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q lam n y))
      (Q.chart ⁻¹' removedSurface B n) (area))
    (hNew : IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q lam (n+1) y))
      (Q.chart ⁻¹' replacementSurface B n) (area))
    (hShared : IntegrableOn (fun y =>
      fluxEntropy (unitSiteDensity B Q lam (n+1) y) - fluxEntropy (unitSiteDensity B Q lam n y))
      (Q.chart ⁻¹' sharedSurface B n) (area)) :
    IntegrableOn (fun z => fluxEntropy (serialStageDensity B n z)) (removedSurface B n) (area) ∧
    IntegrableOn (fun z => fluxEntropy (serialStageDensity B (n+1) z))
      (replacementSurface B n) (area) ∧
    IntegrableOn (fun z =>
      fluxEntropy (serialStageDensity B (n+1) z) - fluxEntropy (serialStageDensity B n z))
      (sharedSurface B n) (area) := by
  let q := unitSiteDensity B Q lam n
  let q' := unitSiteDensity B Q lam (n+1)
  let O := removedSurface B n
  let N := replacementSurface B n
  let C := sharedSurface B n
  have hO : MeasurableSet O := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hN : MeasurableSet N := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hC : MeasurableSet C := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  obtain ⟨hMassO,hMassN,hMassC,_⟩ := unitSiteDensity_mass_balance B n Q hlam
  have ho : IntegrableOn (fun y => fluxEntropy (lam * q y)) (Q.chart ⁻¹' O) (area) :=
    integrable_scaled_entropy hlam hMassO hOld
  have hn : IntegrableOn (fun y => fluxEntropy (lam * q' y)) (Q.chart ⁻¹' N) (area) :=
    integrable_scaled_entropy hlam hMassN hNew
  have hc : IntegrableOn (fun y => fluxEntropy (lam * q' y) - fluxEntropy (lam * q y))
      (Q.chart ⁻¹' C) (area) := by
    refine ((hShared.const_mul lam).add (hMassC.const_mul (lam * Real.log lam))).congr ?_
    exact ae_of_all _ fun y => by
      change lam * (fluxEntropy (q' y) - fluxEntropy (q y)) + (lam * Real.log lam) * (q' y - q y) =
        fluxEntropy (lam * q' y) - fluxEntropy (lam * q y)
      rw [fluxEntropy_rescale hlam (q' y), fluxEntropy_rescale hlam (q y)]
      ring
  have ho' := (integrableOn_placement_iff Q hO _).mpr ho
  have hn' := (integrableOn_placement_iff Q hN _).mpr hn
  have hc' := (integrableOn_placement_iff Q hC _).mpr hc
  refine ⟨?_,?_,?_⟩
  · simpa only [Function.comp_def, q, unitSiteDensity_physical B Q hlam] using ho'
  · simpa only [Function.comp_def, q', unitSiteDensity_physical B Q hlam] using hn'
  · simpa only [Function.comp_def, q, q', unitSiteDensity_physical B Q hlam] using hc'

end
end ABG4.ActualSerialSiteNormalization
