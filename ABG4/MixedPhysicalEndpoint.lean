module

public import ABG4.PhysicalMixedLayoutIntegration
public import ABG4.MixedWindowTrapping

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Filter Harmonic MeasureTheory Set
open scoped Topology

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

end ABG4.PhysicalMixedLayout
