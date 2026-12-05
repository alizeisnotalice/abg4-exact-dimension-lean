module

public import ABG4.RellichR42FarAtlas

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalFarFlux ABG4.PhysicalFarGreen ABG4.PhysicalEntropyFar
open ABG4.PhysicalLongLag ABG4.PhysicalEntropyNear
open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- The exact signed far entropy integral for the assembled site fluxes.
The remaining analytic input is the local squared conormal estimate on
each larger graph cap, measured with the actual chart area. -/
theorem r42_actual_far_signed_entropy
    {D E : Set Space} (hD : IsOpen D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hCone : ∀ R > 0, ShellCone D o R)
    (hpD : pole (1/8) ∈ r42PostSiteDomain D o t)
    (P : R42FarAtlas (r42PostSiteDomain D o t) (r42PostSiteDomain E o t))
    (f : R42FarFlux P.area
      ((harmonicMeasure (r42PostSiteDomain D o t) (pole (1/8))).restrict P.region))
    {exceptional : Set Space} (hExceptional : MeasurableSet exceptional)
    (hArea : P.area exceptional < ⊤)
    (hFloor : ∀ᵐ x ∂P.area, x ∉ exceptional → lam⁻¹ ≤ f.old x)
    (hLocal : ∀ j z, z ∈ P.region ∩ radialShell 0 j →
      let C := ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x ↦ (f.green x)^2) C P.area ∧
      IntegrableOn (fun x ↦ (f.old x)^2) C P.area ∧
      (∫ x in C, (f.green x)^2 ∂P.area) ≤ (2:ℝ)^20 ∧
      (∫ x in C, (f.old x)^2 ∂P.area) ≤ (2:ℝ)^20*(oldValueCap j)^2) :
    Integrable (fun x ↦ fluxEntropy (f.new x)-fluxEntropy (f.old x)) P.area ∧
      (∫ x, fluxEntropy (f.new x)-fluxEntropy (f.old x) ∂P.area) ≤ (farCost:ℝ) := by
  let A := r42PostSiteDomain D o t
  let ν := harmonicMeasure A (pole (1/8))
  have hp : pole (1/8) ∈ A ∩ ball 0 (1/2) := by
    refine ⟨hpD, ?_⟩
    rw [mem_ball, dist_zero_right, pole, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hFar : P.region ⊆ {x | (1/3:ℝ) ≤ ‖x‖} := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (by norm_num : (1/3:ℝ) ≤ 42/100).trans (P.patch_geometry i x hi).2.1.le
  have hGreen : P.area.withDensity (fun x ↦ ENNReal.ofReal (f.green x)) ≤ ν := by
    rw [f.green_density]
    exact Measure.restrict_le_self
  have hBound := far_correction_of_actual_flux (r42PostSiteDomain_isOpen hD o t)
    (r42_oldSite_ae_finiteExit o ht hLower) hp (r42_actual_site_escape_step hD o ht hCone)
    P.measurable_region hFar f.measurable_green.aestronglyMeasurable f.measurable_old.aestronglyMeasurable
    f.measurable_new.aestronglyMeasurable f.green_nonneg f.old_nonneg
    (ae_restrict_of_ae f.compare) hGreen hLocal hExceptional
    (lt_of_le_of_lt (Measure.restrict_le_self _) hArea) (inv_pos.mpr hlam) (ae_restrict_of_ae hFloor)
  have hRest : P.area.restrict P.region = P.area := by
    apply Measure.restrict_eq_self_of_ae_mem
    unfold R42FarAtlas.area
    apply Measure.ae_sum_iff.2
    intro i
    exact (ae_restrict_mem (P.measurable_patch i)).mono fun x hx ↦ mem_iUnion.mpr ⟨i,hx⟩
  simpa only [IntegrableOn, hRest] using hBound

#print axioms r42_actual_far_signed_entropy

end

end ABG4.Periodic
