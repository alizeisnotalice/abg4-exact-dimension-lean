module

public import ABG4.ActualSerialSiteCoreBudget
public import ABG4.ActualSerialSiteFarEntropy
public import ABG4.ActualSerialSiteRimNear
public import ABG4.UnitSiteEntropyCuts

@[expose] public section

namespace ABG4.ActualSerialSiteLedger

open ActualSerialSiteCoreArea ActualSerialSiteFarAtlas ActualSerialSiteNearGeometry ActualSerialSiteNormalization
open ActualSerialSiteRimNear ActualSerialSiteStageInput ActualStageEntropyBalance Harmonic MeasureTheory Metric
open MixedPhaseGeometry MixedSignedEndpoint Periodic PhysicalEdgeStrip PhysicalMixedLayout Rellich RoundedGenerator
open SerialCoreNormalization Set TaperedGenerator UnitSiteEntropyCuts
open scoped ContDiff

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

/-- Each actual serial R42 site pays the sharp signed decrease on the
whole old, new and shared surfaces in one common normalization. -/
theorem actual_serial_unit_decrease {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0)
    (hT : ContDiff ℝ 1 T) (hPer : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    IntegrableOn (fluxEntropy ∘ old) (Q.chart ⁻¹' removedSurface B n) (area) ∧
      IntegrableOn (fluxEntropy ∘ new) (Q.chart ⁻¹' replacementSurface B n) (area) ∧
      IntegrableOn (fun y ↦ fluxEntropy (new y)-fluxEntropy (old y)) (Q.chart ⁻¹' sharedSurface B n) (area) ∧
      unitSiteEntropyIncrement B n Q lam ≤
        -(coreRate*(∫ y in serialUnitCore (taperRoot d) n, old y ∂(area))) := by
  intro Q old new
  let O := Q.chart ⁻¹' removedSurface B n
  let N := Q.chart ⁻¹' replacementSurface B n
  let S := Q.chart ⁻¹' sharedSurface B n
  let W := r42Horizontal ⁻¹' projectedCore
  let C := serialUnitCore (taperRoot d) n
  let near := actualUnitNear d B n
  let shared := fun y ↦ fluxEntropy (new y)-fluxEntropy (old y)
  have hVert (x : Ambient 2) : (1/8:ℝ) ≤ fieldVertical x (taperRoot d x) :=
    r42_taperRoot_vertical_one_eighth_from_boundary hT.continuous hPer d.height d.root hV x
  have hOC : O ∩ W = C := (actual_serial_unit_core_surfaces d B n).1
  have hWO : O \ C = O ∩ r42Horizontal ⁻¹' projectedCoreᶜ := by
    rw [← hOC]
    ext y
    simp only [mem_sdiff,mem_inter_iff,mem_preimage,mem_compl_iff,W]
    tauto
  have hWN : N \ (N ∩ W) = N ∩ r42Horizontal ⁻¹' projectedCoreᶜ := by
    ext y
    simp only [mem_sdiff,mem_inter_iff,mem_preimage,mem_compl_iff,W]
    tauto
  have hFarSet : S \ near = S ∩ {y | (42/100:ℝ) < ‖y‖} := by
    ext y
    change (y ∈ S ∧ ¬ (y ∈ S ∧ dist y 0 ≤ (42/100:ℝ))) ↔
      y ∈ S ∧ (42/100:ℝ) < ‖y‖
    by_cases hy : y ∈ S <;> simp [hy,dist_zero_right]
  obtain ⟨hCoreMass,hCoreEntropy,hFloor,hCoreOld,hCoreNew⟩ := actual_serial_true_core_budget
    d B n hlam hRight hT hPer hV hMean hSlope hRise
  obtain ⟨⟨hRimOldInt,hRimNewInt⟩,_,_,hRimOld,hRimNew⟩ :=
    actual_serial_true_rim_bounds_with_integrability d B n hlam hRight hT.continuous hSlope hVert hRise
  obtain ⟨hNearInt,hNear⟩ := actual_serial_true_shared_near_bound d B n hlam hRight
    hT.continuous hSlope hVert hRise (by rw [hOC]; exact hCoreMass)
  obtain ⟨hFarInt,hFar⟩ := actualSerial_far_signed_entropy B n hlam hRight
  have hOldSub : C ⊆ O := hOC ▸ inter_subset_left
  have hNewSub : N ∩ W ⊆ N := inter_subset_left
  have hNearSub : near ⊆ S := inter_subset_left
  have hOldMeas : MeasurableSet O := (isClosed_frontier.measurableSet.diff
    isClosed_frontier.measurableSet).preimage Q.chart.continuous.measurable
  have hNewMeas : MeasurableSet N := (isClosed_frontier.measurableSet.diff
    isClosed_frontier.measurableSet).preimage Q.chart.continuous.measurable
  have hWMeas : MeasurableSet W := measurableSet_projectedCore.preimage r42Horizontal.continuous.measurable
  have hCMeas : MeasurableSet C := hOC ▸ hOldMeas.inter hWMeas
  have hOldInt : IntegrableOn (fluxEntropy ∘ old) O (area) := by
    rw [← union_sdiff_cancel hOldSub]
    exact hCoreOld.union (hWO.symm ▸ hRimOldInt)
  have hNewInt : IntegrableOn (fluxEntropy ∘ new) N (area) := by
    rw [← union_sdiff_cancel hNewSub]
    exact hCoreNew.union (hWN.symm ▸ hRimNewInt)
  have hSharedInt : IntegrableOn shared S (area) := by
    rw [← union_sdiff_cancel hNearSub]
    exact hNearInt.union (hFarSet.symm ▸ hFarInt)
  have hSite := unitSiteEntropyIncrement_le_of_component_estimates B n Q lam
    hCMeas (hNewMeas.inter hWMeas) (measurableSet_actualUnitNear d B n) hOldSub hNewSub hNearSub
    hOldInt hNewInt hSharedInt hCoreEntropy (hWO.symm ▸ hRimOld) (hWN.symm ▸ hRimNew) hNear
    (hFarSet.symm ▸ hFar) hFloor.le
  exact ⟨hOldInt,hNewInt,hSharedInt,by simpa only [neg_mul] using hSite⟩

/-- The positive incident slope and the signed estimate are obtained at
every actual serial site. The decrease assigns the same old core mass
used by the width-group age proof. -/
theorem exists_actualUnitSiteEstimates {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d))
    (hT : ContDiff ℝ 1 T) (hPer : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ))
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d))) :
    ∃ H : UnitSiteEstimates B, ∀ n : ℕ,
      H.decrease n = coreRate*(∫ y in serialUnitCore (taperRoot d) n,
        unitSiteDensity B (serialPlacement (taperRoot d) n) (H.slope n) n y ∂(area)) := by
  have hSlopeData (n : ℕ) : let Q := serialPlacement (taperRoot d) n
      ∃ lam : ℝ, 0 < lam ∧ HasDerivWithinAt
        (fun s : ℝ ↦ planarFluxPotential (stage B 1 n) (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0 := by
    obtain ⟨lam,hp,hs,_,_⟩ := r42_actual_serial_orientedSiteData B 1 n
    exact ⟨lam,hp,hs⟩
  choose lam hLam hRight using hSlopeData
  have hLoc (n : ℕ) := actual_serial_unit_decrease d B n (hLam n) (hRight n)
    hT hPer hV hMean hSlope hRise
  refine ⟨{
    slope := lam
    positive_slope := hLam
    decrease := fun n ↦ coreRate*(∫ y in serialUnitCore (taperRoot d) n,
      unitSiteDensity B (serialPlacement (taperRoot d) n) (lam n) n y ∂(area))
    old_entropy := fun n ↦ (hLoc n).1
    new_entropy := fun n ↦ (hLoc n).2.1
    shared_entropy := fun n ↦ (hLoc n).2.2.1
    signed_decrease := fun n ↦ (hLoc n).2.2.2 }, fun _ ↦ rfl⟩

end

end ABG4.ActualSerialSiteLedger
