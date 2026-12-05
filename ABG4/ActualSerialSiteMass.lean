module

public import ABG4.ActualSerialStageDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

namespace ABG4.ActualSerialSiteMass

open ActualSerialStageDensity ActualStageEntropyBalance Harmonic MeasureTheory MixedPhaseGeometry
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- Restrict the genuine serial flux to any measurable part of its literal frontier. -/
theorem serialFlux_restrict_withDensity (B : GeneratorBounds t) (n : ℕ)
    {A : Set (Ambient 3)} (hA : MeasurableSet A) (hFront : A ⊆ frontier (stage B 1 n)) :
    (siteFlux B n).restrict A =
      ((area).restrict A).withDensity (fun x => ENNReal.ofReal (serialStageDensity B n x)) := by
  rw [siteFlux_eq_withDensity_serialStageDensity, restrict_withDensity hA, siteArea,
    Measure.restrict_restrict_of_subset hFront]

private theorem graft_subset (B : GeneratorBounds t) (n : ℕ) :
    graftStage 1 (positiveProfile B) (tree t 1).site n ⊆ horizontalPyramid :=
  graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n

private theorem changed_in_aperture (B : GeneratorBounds t) (n m : ℕ) :
    frontier (stage B 1 n) \ frontier (stage B 1 m) ⊆ openFootprintWindow := by
  intro x hx
  by_contra hxW
  have heq : frontier (stage B 1 n) ∩ openFootprintWindowᶜ =
      frontier (stage B 1 m) ∩ openFootprintWindowᶜ := by rw [frontier_outside_aperture,
        frontier_outside_aperture]
  have hx' : x ∈ frontier (stage B 1 n) ∩ openFootprintWindowᶜ := ⟨hx.1, hxW⟩
  rw [heq] at hx'
  exact hx.2 hx'.1

private theorem serialFlux_restrict_finite (B : GeneratorBounds t) (n : ℕ)
    {A : Set (Ambient 3)} (hA : MeasurableSet A) (hWin : A ⊆ openFootprintWindow) :
    IsFiniteMeasure ((siteFlux B n).restrict A) := by
  constructor
  have h := horizontalRootMeasure_apply_eq_planarEntranceMeasure (graft_subset B n) (site_open B n) hA hWin
  change horizontalRootMeasure _ A = (siteFlux B n) A at h
  rw [Measure.restrict_apply_univ, ← h]
  exact measure_lt_top _ _

private theorem real_density_integrable_and_mass {σ ν : Measure (Ambient 3)} [IsFiniteMeasure ν]
    {f : Ambient 3 → ℝ} (hf : Measurable f) (h₀ : 0 ≤ᵐ[σ] f)
    (hν : ν = σ.withDensity (fun x => ENNReal.ofReal (f x))) :
    Integrable f σ ∧ ν.real univ = ∫ x, f x ∂σ := by
  have hFin : (∫⁻ x, ENNReal.ofReal (f x) ∂σ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hν]
    exact measure_ne_top _ _
  refine ⟨?_, ?_⟩
  · exact (integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable hFin).congr
      (h₀.mono fun _ hx => ENNReal.toReal_ofReal hx)
  · rw [hν, measureReal_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      integral_eq_lintegral_of_nonneg_ae h₀ hf.aestronglyMeasurable]

/-- The true common frontier has a finite nonnegative gain, even though its
old and new Brownian entrance fluxes may individually be infinite. -/
theorem whole_shared_flux_gain (B : GeneratorBounds t) (n : ℕ) :
    ∃ gain : Measure (Ambient 3), IsFiniteMeasure gain ∧
      (siteFlux B n).restrict (sharedSurface B n) + gain =
        (siteFlux B (n+1)).restrict (sharedSurface B n) ∧
      (siteFlux B n).real (removedSurface B n) -
        (siteFlux B (n+1)).real (replacementSurface B n) = gain.real univ := by
  let D := stage B 1 n
  let U := stage B 1 (n+1)
  let C := sharedSurface B n
  have hD := site_open B n
  have hU := site_open B (n+1)
  have hSub : D ⊆ U := fluidStage_monotone 1 (positiveProfile B) (tree t 1).site (Nat.le_succ n)
  have hUpper : upperHalfSpace 2 ⊆ D := subset_union_left
  have hLower := horizontalRoot_bounded_below (graft_subset B (n+1))
  have hOutside (j : ℕ) : ∀ x ∉ rootFootprint, planeEmbed x ∉ stage B 1 j :=
    fun _ hx => planeEmbed_outside_horizontalRoot (graft_subset B j) hx
  have hQ : volume rootFootprint < ⊤ := by rw [volume_rootFootprint]; exact ENNReal.one_lt_top
  obtain ⟨g, hFinite, _, _, hSmall, _, hMass⟩ :=
    planarEntranceMeasure_nested_balance hD hU hUpper hSub hLower measurableSet_rootFootprint
      hQ (hOutside (n+1))
  refine ⟨g, hFinite, ?_, hMass⟩
  rw [siteFlux, siteFlux,
    planarEntranceMeasure_eq_restricted_add_unmoved hD measurableSet_rootFootprint (hOutside n),
    planarEntranceMeasure_eq_restricted_add_unmoved hU measurableSet_rootFootprint (hOutside (n+1)),
    Measure.restrict_add, Measure.restrict_add]
  rw [sharedSurface, add_right_comm, hSmall]

/-- Conservation as finite real integrals on the two changed surfaces and
the signed density difference on the entire common frontier. -/
theorem serialSiteDensity_mass_balance (B : GeneratorBounds t) (n : ℕ) :
    let q := serialStageDensity B n
    let q' := serialStageDensity B (n+1)
    IntegrableOn q (removedSurface B n) (area) ∧
    IntegrableOn q' (replacementSurface B n) (area) ∧
    IntegrableOn (fun x => q' x - q x) (sharedSurface B n) (area) ∧
    (∫ x in removedSurface B n, q x ∂(area)) -
      (∫ x in replacementSurface B n, q' x ∂(area)) =
        ∫ x in sharedSurface B n, q' x - q x ∂(area) := by
  let q := serialStageDensity B n
  let q' := serialStageDensity B (n+1)
  let O := removedSurface B n
  let N := replacementSurface B n
  let C := sharedSurface B n
  let σ := (area).restrict C
  have hO : MeasurableSet O := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hN : MeasurableSet N := isClosed_frontier.measurableSet.diff isClosed_frontier.measurableSet
  have hC : MeasurableSet C := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
  have := serialFlux_restrict_finite B n hO (changed_in_aperture B n (n+1))
  have := serialFlux_restrict_finite B (n+1) hN (changed_in_aperture B (n+1) n)
  obtain ⟨hIntO,hMassO⟩ := real_density_integrable_and_mass (measurable_serialStageDensity B n)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (serialFlux_restrict_withDensity B n hO sdiff_subset)
  obtain ⟨hIntN,hMassN⟩ := real_density_integrable_and_mass (measurable_serialStageDensity B (n+1))
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (serialFlux_restrict_withDensity B (n+1) hN sdiff_subset)
  obtain ⟨g, hFinite, hGain, hMass⟩ := whole_shared_flux_gain B n
  have hσ : σ = (siteArea B n).restrict C := by
    rw [siteArea, Measure.restrict_restrict_of_subset (show C ⊆ _ from inter_subset_left)]
  have : SigmaFinite σ := hσ.symm ▸ inferInstanceAs (SigmaFinite ((siteArea B n).restrict C))
  have hOld := serialFlux_restrict_withDensity B n hC (show C ⊆ _ from inter_subset_left)
  have hNew := serialFlux_restrict_withDensity B (n+1) hC (show C ⊆ _ from inter_subset_right)
  have hAc : g ≪ σ := by
    intro A hA
    have ha := congrArg (fun μ : Measure (Ambient 3) => μ A) hGain
    rw [hNew, add_apply, withDensity_absolutelyContinuous _ _ hA, add_eq_zero] at ha
    exact ha.2
  have hRep : g = σ.withDensity (g.rnDeriv σ) := (Measure.withDensity_rnDeriv_eq _ _ hAc).symm
  have hAdd := hGain
  rw [hOld, hNew, hRep, ← withDensity_add_left (measurable_serialStageDensity B n).ennreal_ofReal] at hAdd
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    ((measurable_serialStageDensity B n).ennreal_ofReal.add (Measure.measurable_rnDeriv g σ)).aemeasurable
    (measurable_serialStageDensity B (n+1)).ennreal_ofReal.aemeasurable).mp hAdd
  have hToReal : (fun x => (g.rnDeriv σ x).toReal) =ᵐ[σ] (fun x => q' x - q x) := by
    filter_upwards [hAE, Measure.rnDeriv_lt_top g σ] with x hx hFin
    change ENNReal.ofReal (q x) + g.rnDeriv σ x = ENNReal.ofReal (q' x) at hx
    have he := congrArg ENNReal.toReal hx
    have h₀ : 0 ≤ q x := ENNReal.toReal_nonneg
    have h₁ : 0 ≤ q' x := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hFin.ne, ENNReal.toReal_ofReal h₀,
      ENNReal.toReal_ofReal h₁] at he
    change (g.rnDeriv σ x).toReal = q' x - q x
    linarith only [he]
  have hGainDensity : g = σ.withDensity (fun x => ENNReal.ofReal (q' x - q x)) := by
    rw [hRep]
    apply withDensity_congr_ae
    filter_upwards [hToReal, Measure.rnDeriv_lt_top g σ] with x hx hFin
    rw [← hx, ENNReal.ofReal_toReal hFin.ne]
  have hOrder : 0 ≤ᵐ[σ] (fun x => q' x - q x) :=
    hToReal.mono fun z hz => hz ▸ ENNReal.toReal_nonneg
  have hMeas := (measurable_serialStageDensity B (n+1)).sub (measurable_serialStageDensity B n)
  obtain ⟨hIntC,hMassC⟩ := real_density_integrable_and_mass hMeas hOrder hGainDensity
  change IntegrableOn q O _ ∧ IntegrableOn q' N _ ∧ IntegrableOn (fun x => q' x - q x) C _ ∧ _
  refine ⟨hIntO,hIntN,hIntC,?_⟩
  have hMass' : ((siteFlux B n).restrict O).real univ -
      ((siteFlux B (n+1)).restrict N).real univ = g.real univ := by
    simpa only [measureReal_restrict_apply_univ] using hMass
  rw [hMassO, hMassN, hMassC] at hMass'
  exact hMass'

end
end ABG4.ActualSerialSiteMass
