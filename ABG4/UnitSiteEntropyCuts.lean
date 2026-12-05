module

public import ABG4.ActualSerialSiteStageInput
public import ABG4.MixedSignedEndpoint
public import ABG4.PhysicalEntropyNear

@[expose] public section

namespace ABG4.UnitSiteEntropyCuts

open ActualSerialSiteNormalization ActualStageEntropyBalance Harmonic MeasureTheory
open MixedSignedEndpoint PhysicalEntropyNear PhysicalMixedLayout PhysicalStage RoundedGenerator Set

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

variable {t : Ambient 2 → ℝ}

/-- The signed integral of the actual normalized site splits into the
core, rim, near shared and far shared integrals on their original surface
measures. The component estimates bound the signed decrease. -/
theorem unitSiteEntropyIncrement_le_of_component_estimates
    (B : GeneratorBounds t) (n : ℕ) (Q : OctadicPlacement) (lam : ℝ)
    {oldCore newCore near : Set (Ambient 3)}
    (hOldCore : MeasurableSet oldCore) (hNewCore : MeasurableSet newCore) (hNear : MeasurableSet near)
    (hOldSub : oldCore ⊆ Q.chart ⁻¹' removedSurface B n)
    (hNewSub : newCore ⊆ Q.chart ⁻¹' replacementSurface B n)
    (hNearSub : near ⊆ Q.chart ⁻¹' sharedSurface B n) :
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let oldEntropy := fun y => fluxEntropy (old y)
    let newEntropy := fun y => fluxEntropy (new y)
    let shared := fun y => newEntropy y-oldEntropy y
    let oldMass := ∫ y in oldCore, old y ∂(area)
    IntegrableOn oldEntropy (Q.chart ⁻¹' removedSurface B n) (area) →
    IntegrableOn newEntropy (Q.chart ⁻¹' replacementSurface B n) (area) →
    IntegrableOn shared (Q.chart ⁻¹' sharedSurface B n) (area) →
    (∫ y in newCore, newEntropy y ∂(area)) - (∫ y in oldCore, oldEntropy y ∂(area)) ≤
      -(Certificate.periodGain : ℝ)*oldMass+(Certificate.coreEntropy : ℝ) →
    |∫ y in (Q.chart ⁻¹' removedSurface B n) \ oldCore, oldEntropy y ∂(area)| ≤
      (Certificate.rim : ℝ)+90*(Certificate.oldRim : ℝ) →
    |∫ y in (Q.chart ⁻¹' replacementSurface B n) \ newCore, newEntropy y ∂(area)| ≤
      (Certificate.rim : ℝ)+90*(Certificate.newRim : ℝ) →
    (∫ y in near, shared y ∂(area)) ≤
      77*max ((1:ℝ)/(2:ℝ)^27) ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) →
    (∫ y in (Q.chart ⁻¹' sharedSurface B n) \ near, shared y ∂(area)) ≤ (farCost : ℝ) →
    (Certificate.aMin : ℝ) ≤ oldMass →
    unitSiteEntropyIncrement B n Q lam ≤ -coreRate*oldMass := by
  intro old new oldEntropy newEntropy shared oldMass hOldInt hNewInt hSharedInt
    hCore hOldRim hNewRim hNearEntropy hFarEntropy hLower
  have hCertified := normalized_site_decrement hCore hOldRim hNewRim hNearEntropy hFarEntropy hLower
  have hRate : coreRate = (Certificate.periodGain:ℝ)-(Certificate.errorCap:ℝ)/(Certificate.aMin:ℝ) := by
    unfold coreRate
    push_cast
    rfl
  have hOld := setIntegral_sdiff hOldCore hOldInt hOldSub
  have hNew := setIntegral_sdiff hNewCore hNewInt hNewSub
  have hShared := setIntegral_sdiff hNear hSharedInt hNearSub
  rw [hRate]
  change (∫ y in Q.chart ⁻¹' sharedSurface B n, shared y ∂(area)) +
    (∫ y in Q.chart ⁻¹' replacementSurface B n, newEntropy y ∂(area)) -
    (∫ y in Q.chart ⁻¹' removedSurface B n, oldEntropy y ∂(area)) ≤ _
  linarith only [hOld,hNew,hShared,hCertified]

end
end ABG4.UnitSiteEntropyCuts
