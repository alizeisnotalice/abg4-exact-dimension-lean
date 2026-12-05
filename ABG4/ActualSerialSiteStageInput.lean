module

public import ABG4.ActualSerialSiteNormalization

@[expose] public section

namespace ABG4.ActualSerialSiteStageInput

open ActualSerialStageDensity ActualSerialSiteNormalization ActualStageEntropyBalance Finset
open Harmonic MeasureTheory MixedHighStageArea MixedHighStageEntropy PhysicalStage
open PhysicalMixedLayout RoundedGenerator
open scoped ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- The remaining signed estimates on the two changes and full shared
surface, in the actual serial site's unit chart. The old and new densities
use one and the same incident slope. -/
structure UnitSiteEstimates (B : GeneratorBounds t) where
  slope : ℕ → ℝ
  positive_slope : ∀ n, 0 < slope n
  decrease : ℕ → ℝ
  old_entropy : ∀ n,
    let Q := serialPlacement t n
    IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q (slope n) n y))
      (Q.chart ⁻¹' removedSurface B n) (area)
  new_entropy : ∀ n,
    let Q := serialPlacement t n
    IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q (slope n) (n+1) y))
      (Q.chart ⁻¹' replacementSurface B n) (area)
  shared_entropy : ∀ n,
    let Q := serialPlacement t n
    IntegrableOn (fun y => fluxEntropy (unitSiteDensity B Q (slope n) (n+1) y) -
      fluxEntropy (unitSiteDensity B Q (slope n) n y)) (Q.chart ⁻¹' sharedSurface B n) (area)
  signed_decrease : ∀ n,
    unitSiteEntropyIncrement B n (serialPlacement t n) (slope n) ≤ -decrease n

def physicalSiteDecrease {B : GeneratorBounds t} (H : UnitSiteEstimates B) (n : ℕ) : ℝ :=
  octadicScale (serialPlacement t n).exponent ^ 2 * H.slope n * H.decrease n

def physicalWidthDecrease {B : GeneratorBounds t} (H : UnitSiteEstimates B) (k : ℕ) : ℝ :=
  widthDecrease t (physicalSiteDecrease H) k

/-- Unit-site signed estimates yield exactly the physical group decrements
in the actual stage-grid entropy inequality. -/
theorem actual_stage_entropy_of_unit_site_estimates (B : GeneratorBounds t)
    (H : UnitSiteEstimates B) (m : ℕ) :
    ∃ f : Ambient 3 → ℝ,
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      Integrable (fun z => f z * Real.log (f z)) (stageSurfaceMeasure B m) ∧
      (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
      (∫ z, f z * Real.log (f z) ∂stageSurfaceMeasure B m) ≤
        -(∑ k ∈ range m, physicalWidthDecrease H k) := by
  have hInt (n : ℕ) := serialSiteEntropy_integrable_of_unitSite B n (serialPlacement t n)
    (H.positive_slope n) (H.old_entropy n) (H.new_entropy n) (H.shared_entropy n)
  let F := actualSiteDensities B (serialStageEntropy_integrable_of_signed_changes B
    (fun n => (hInt n).2.2) (fun n => (hInt n).2.1))
  have hBound (n : ℕ) : actualSiteIncrement B F n ≤ -(physicalSiteDecrease H n) := by
    rw [actualSiteIncrement_eq_unitSiteEntropyIncrement B F rfl n _ (H.positive_slope n)
      (H.old_entropy n) (H.new_entropy n) (H.shared_entropy n), physicalSiteDecrease, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (H.signed_decrease n)
      (mul_nonneg (sq_nonneg _) (H.positive_slope n).le)
  exact actual_stage_entropy_of_signed_sites B F (physicalSiteDecrease H)
    (fun n => (hInt n).2.2) hBound m

end
end ABG4.ActualSerialSiteStageInput
