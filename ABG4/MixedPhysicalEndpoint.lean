module

public import ABG4.PhysicalMixedLayoutIntegration
public import ABG4.MixedWindowTrapping
public import ABG4.MixedShiftedPower

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Filter Harmonic MeasureTheory Set
open scoped Topology

local instance {count : ℕ → ℕ} : MeasurableSpace (OrganizedSites.Word count) := ⊤

/-- The physical mixed box has the literal R42 endpoint from the homogeneous
rates and the all-prefix word transfer. Full coverage, second moments and
the Euclidean ball bounds are consequences of its actual geometry and flux. -/
theorem mixedBox_rational_endpoint_of_word_transfer {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁)
    (surplus : (2+21667200125/953884995657993)*χ₁ < h₁)
    (T : PhysicalWordTransfer (PhysicalAddressCode.ofGeometry (geometry B (pstar χ₀ χ₁ h₁)))
      (physicalRootProbability (mixedGraft B (pstar χ₀ χ₁ h₁))) (pstar χ₀ χ₁ h₁) (positiveProfile B)
      (fun b => if b then h₁ else 2*χ₀) (fun b => if b then χ₁ else χ₀)) :
    let D := mixedBox B (pstar χ₀ χ₁ h₁)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
      (𝓝 (2+21667200125/953884995657993))) ∧
    upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  have he : endpoint = (2:ℝ)+21667200125/953884995657993 := by
    norm_num [endpoint,Certificate.gain]
  let p := pstar χ₀ χ₁ h₁
  obtain ⟨M⟩ := mixed_step_moments B p
  have h := mixedBox_endpoint_of_actual_wordLaws B c₀ c₁ (he.symm ▸ surplus) T M
    (mixed_root_generation_coverage B p) _ _ (mixed_root_window_trapping B p)
  simpa only [he] using h

/-- The literal whole-law endpoint given the checked generator and its two
homogeneous rates. The word comparison and long-run convergence are constructed
from the actual mixed graft and each of its shifted roots. -/
theorem mixedBox_rational_endpoint_of_homogeneous_rates {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁)
    (surplus : (2+21667200125/953884995657993)*χ₁ < h₁)
    (homogeneous : ∀ label, ∀ᵐ z ∂(MixedLongRunTransfer.homogeneousExperiment B label).law,
      Tendsto (fun k => blockInformation ((MixedLongRunTransfer.homogeneousExperiment B label).wordLaw k) k
        ((MixedLongRunTransfer.homogeneousExperiment B label).code.word 0 k z)) atTop
        (𝓝 (if label then h₁ else 2*χ₀)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k
        ((MixedLongRunTransfer.homogeneousExperiment B label).code.word 0 k z)) atTop
        (𝓝 (if label then χ₁ else χ₀))) :
    let D := mixedBox B (pstar χ₀ χ₁ h₁)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
      (𝓝 (2+21667200125/953884995657993))) ∧
    upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨T⟩ := MixedShiftedPower.actual_word_transfer_from_homogeneous_rates B (pstar χ₀ χ₁ h₁)
    (fun b => if b then h₁ else 2*χ₀) (fun b => if b then χ₁ else χ₀) homogeneous
  exact mixedBox_rational_endpoint_of_word_transfer B c₀ c₁ surplus T

end ABG4.PhysicalMixedLayout
