module

public import ABG4.MixedHomogeneousCoding
public import ABG4.MixedHomogeneousFlat
public import ABG4.MixedPhysicalEndpoint

@[expose] public section

namespace ABG4.MixedHomogeneousEndpoint

open Filter Harmonic MeasureTheory MixedLongRunTransfer MixedHomogeneousAddress
open MixedHomogeneousCoding MixedHomogeneousFlat MixedShiftedPower OrganizedSites PhysicalMixedLayout Set
open scoped ENNReal Topology

noncomputable section

local instance labelMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Label count) := ⊤
local instance labelMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Label count) := ⟨fun _ => trivial⟩
local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤

/-- A certified surplus for an equivalent ergodic law of the actual high
seed suffices for the calibrated literal mixed six-face endpoint. -/
theorem actual_mixed_endpoint_from_high_stationary_surplus
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (ν : Measure (ℕ → Label (Alphabet t))) [IsProbabilityMeasure ν]
    (hErg : Ergodic (ABG5.addressShift 1) ν)
    (hTo : seedAddressLaw B true ≪ ν) (hFrom : ν ≪ seedAddressLaw B true)
    (hEntropy : Summable fun b : Label (Alphabet t) => Real.negMulLog (ν.real {x | x 0 = b}))
    (hWidth : Integrable (fun x : ℕ → Label (Alphabet t) => letterLogWidth (x 0)) ν)
    (hSurplus :
      (2+21667200125/953884995657993)*(∫ x, letterLogWidth (x 0) ∂ν) <
        (∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν)) :
    let h₁ := ∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν
    let χ₁ := ∫ x, letterLogWidth (x 0) ∂ν
    ∃ χ₀ > 0,
      let D := mixedBox B (pstar χ₀ χ₁ h₁)
      let μ := harmonicMeasure D 0
      IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  intro h₁ χ₁
  obtain ⟨χ₀,hχ₀,hFlat⟩ := actual_flat_homogeneous_rates B
  obtain ⟨hχ₁,hHigh⟩ := seed_rates_of_stationary B true hErg hTo hFrom hEntropy hWidth
  let p := pstar χ₀ χ₁ h₁
  let hRate (b : Bool) := if b then h₁ else 2*χ₀
  let χRate (b : Bool) := if b then χ₁ else χ₀
  have hSeeds (label : Bool) : ∀ᵐ z ∂(homogeneousExperiment B label).law,
      Tendsto (fun k => blockInformation ((homogeneousExperiment B label).wordLaw k) k
        ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 (hRate label)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k
        ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 (χRate label)) := by
    cases label
    · exact hFlat
    · exact hHigh
  obtain ⟨T⟩ := actual_word_transfer_from_homogeneous_rates B p hRate χRate hSeeds
  exact ⟨χ₀,hχ₀,mixedBox_rational_endpoint_of_word_transfer B hχ₀ hχ₁ hSurplus T⟩

/-- A genuine stationary law of the actual high seed exists, with a
positive width rate. A strict surplus for that law gives the calibrated
rational endpoint on the same literal six-face construction. -/
theorem actual_stationary_high_seed_and_calibrated_endpoint
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    ∃ ν : Measure (ℕ → Label (Alphabet t)), IsProbabilityMeasure ν ∧
      Ergodic (ABG5.addressShift 1) ν ∧
      ν ≪ seedAddressLaw B true ∧ seedAddressLaw B true ≪ ν ∧
      let h₁ := ∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν
      let χ₁ := ∫ x, letterLogWidth (x 0) ∂ν
      0 < χ₁ ∧
      ((2+21667200125/953884995657993)*χ₁ < h₁ →
        ∃ χ₀ > 0,
          let D := mixedBox B (pstar χ₀ χ₁ h₁)
          let μ := harmonicMeasure D 0
          IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
          μ (frontier D)ᶜ = 0 ∧
          (∀ᵐ z ∂μ, Tendsto (localDimensionQuotient μ z) (𝓝[>] 0)
            (𝓝 (2+21667200125/953884995657993))) ∧
          upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993)) := by
  obtain ⟨ν,hProb,hErg,hFrom,hTo,hWidth,hEntropy,hχ,_⟩ := actual_homogeneous_stationary_rates B true
  let _ := hProb
  exact ⟨ν,hProb,hErg,hFrom,hTo,hχ,
    actual_mixed_endpoint_from_high_stationary_surplus B ν hErg hTo hFrom hEntropy hWidth⟩

end
end ABG4.MixedHomogeneousEndpoint
