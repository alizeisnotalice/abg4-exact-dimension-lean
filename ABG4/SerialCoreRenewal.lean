module

public import ABG4.ActualSerialSiteStageInput
public import ABG4.PhysicalGroupFluxLaw
public import ABG4.PhysicalEdgeStrip
public import ABG4.MixedSignedEndpoint

@[expose] public section

namespace ABG4.SerialCoreRenewal

open ActualSerialSiteStageInput ActualStageEntropyBalance Finset Harmonic MeasureTheory
open Filter MixedHighStageArea MixedHighStageEntropy MixedSignedEndpoint
open PhysicalMixedLongWidth
open MixedPhaseGeometry OrganizedSites PhysicalEdgeStrip PhysicalGroupFluxLaw PhysicalMixedLayout
open PhysicalMixedPreGroup PhysicalStage RoundedGenerator Set SixFaces WidthAgeFlux WidthAgeGeometry
open scoped ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem serial_stage_lower (B : GeneratorBounds t) (p : ℝ) (n : ℕ) :
    ∀ z ∈ stage B p n, -(1/10:ℝ) ≤ z.ofLp 2 := by
  intro z hz
  apply horizontalRoot_bounded_below (mixedGraft_topology B p).1 z
  rw [eventualFluid_eq_union_stages]
  exact mem_iUnion.mpr ⟨n,hz⟩

private theorem core_plane_outside_serial (B : GeneratorBounds t) (p : ℝ) (n : ℕ)
    {S : Set (Ambient 2)} (hS : S ⊆ projectedCore) :
    oldPlaneHit ((tree t p).site n).placement S ⊆ (stage B p n)ᶜ := by
  let s := (tree t p).site n
  let Q := s.placement
  intro z hz hIn
  let y := Q.chart.symm z
  change y.ofLp 2 = 0 ∧ dropLast y ∈ S at hz
  have hc := hS hz.2
  have hd : (Certificate.d : ℝ) < 1/2 := by
    norm_num [Certificate.d, Certificate.a, Certificate.w]
  have hPos (j : Fin 2) : |(dropLast y).ofLp j| < 1/2 := by
    have hLo : -(Certificate.d : ℝ) ≤ (dropLast y).ofLp j := by
      fin_cases j
      · exact hc.1.1
      · exact hc.2.1
    have hHi : (dropLast y).ofLp j ≤ (Certificate.d : ℝ) := by
      fin_cases j
      · exact hc.1.2
      · exact hc.2.2
    exact abs_lt.mpr ⟨by linarith only [hLo,hd],hHi.trans_lt hd⟩
  have hWin : y ∈ horizontalPyramid := by
    intro j
    change |y.ofLp 2| < (1/5)*(1/2-|(dropLast y).ofLp j|)
    rw [hz.1, abs_zero]
    exact mul_pos (by norm_num) (sub_pos.mpr (hPos j))
  have hBoth : z ∈ stage B p n ∩ siteWindow s := ⟨hIn,⟨y,hWin,Q.chart.apply_symm_apply z⟩⟩
  have hFlat : stage B p n ∩ siteWindow s = siteOldFluid s := actual_stage_flat B p n
  rw [hFlat] at hBoth
  obtain ⟨u,hu,he⟩ := hBoth
  have hEq : u = y := Q.chart.injective (he.trans (Q.chart.apply_symm_apply z).symm)
  have hu₀ : 0 < u.ofLp 2 := hu.2
  rw [hEq,hz.1] at hu₀
  exact (lt_irrefl _ hu₀)

/-- The same finite Brownian root experiment sees at least as much core
mass immediately before the serial site as at the start of its width.
The planar target stays outside both stages. -/
theorem preGroup_coreLaw_le_serial_coreLaw (B : GeneratorBounds t) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight t) p) k)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) (hCore : S ⊆ projectedCore) :
    oldPlaneLaw (preGroupFluid B p k) ((tree t p).site n).placement S ≤
      oldPlaneLaw (stage B p n) ((tree t p).site n).placement S := by
  let Q := ((tree t p).site n).placement
  have hPre := preGroup_isOpen B p k
  have hOld : IsOpen (stage B p n) := fluidStage_open _ _ _ _
  have hLow := serial_stage_lower B p n
  have hSub : preGroupFluid B p k ⊆ stage B p n := by
    exact fluidStage_monotone p (positiveProfile B) (tree t p).site
      (Finset.mem_Ico.mp hn).1
  have hMeas := measurableSet_oldPlaneHit Q hS
  rw [oldPlaneLaw_apply hPre Q hS, oldPlaneLaw_apply hOld Q hS,
    rootObservation_marginal hPre (fun z hz => hLow z (hSub hz)) hMeas,
    rootObservation_marginal hOld hLow hMeas, rootStartingLaw,
    ← restrictedEntranceMeasure_apply hPre rootFootprint hMeas,
    ← restrictedEntranceMeasure_apply hOld rootFootprint hMeas]
  exact restrictedEntranceMeasure_le_of_target_subset_compl hPre hOld hSub hLow rootFootprint
    hMeas (core_plane_outside_serial B p n hCore)

/-- Finite root aperture charges at the beginning of the actual width. -/
def preGroupCoreMass (B : GeneratorBounds t) (k : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
    oldPlaneLaw (preGroupFluid B 1 k) ((tree t 1).site n).placement projectedCore

/-- Finite root aperture charges immediately before each serial site. -/
def serialCoreMass (B : GeneratorBounds t) (k : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
    oldPlaneLaw (stage B 1 n) ((tree t 1).site n).placement projectedCore

theorem preGroupCoreMass_le_serialCoreMass (B : GeneratorBounds t) (k : ℕ) :
    preGroupCoreMass B k ≤ serialCoreMass B k := by
  exact sum_le_sum fun _ hn => preGroup_coreLaw_le_serial_coreLaw B 1 hn
    measurableSet_projectedCore subset_rfl

theorem serialCoreMass_ne_top (B : GeneratorBounds t) (k : ℕ) :
    serialCoreMass B k ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro n _
  rw [oldPlaneLaw_apply (site_open B n) _ measurableSet_projectedCore]
  exact measure_ne_top _ _

theorem preGroupCoreMass_ne_top (B : GeneratorBounds t) (k : ℕ) :
    preGroupCoreMass B k ≠ ⊤ :=
  ne_top_of_le_ne_top (serialCoreMass_ne_top B k) (preGroupCoreMass_le_serialCoreMass B k)

/-- The physical signed width decrement controls both charges once the
local unit-site estimate controls the actual serial core. -/
theorem physicalWidthDecrease_controls_actual_cores (B : GeneratorBounds t)
    (H : UnitSiteEstimates B) {rate : ℝ} (hr : 0 ≤ rate) (k : ℕ)
    (hSite : ∀ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
      rate*(oldPlaneLaw (stage B 1 n) ((tree t 1).site n).placement projectedCore).toReal ≤
        physicalSiteDecrease H n) :
    rate*(preGroupCoreMass B k).toReal ≤ physicalWidthDecrease H k ∧
      rate*(serialCoreMass B k).toReal ≤ physicalWidthDecrease H k := by
  have hSerial : rate*(serialCoreMass B k).toReal ≤ physicalWidthDecrease H k := by
    have hFinite (n : ℕ) : oldPlaneLaw (stage B 1 n)
        ((tree t 1).site n).placement projectedCore ≠ ⊤ := by
      rw [oldPlaneLaw_apply (site_open B n) _ measurableSet_projectedCore]
      exact measure_ne_top _ _
    rw [serialCoreMass, ENNReal.toReal_sum (fun n _ => hFinite n), mul_sum,
      physicalWidthDecrease, widthDecrease]
    exact sum_le_sum hSite
  exact ⟨(mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (serialCoreMass_ne_top B k) (preGroupCoreMass_le_serialCoreMass B k))
    hr).trans hSerial,hSerial⟩

/-- The calibrated endpoint uses the finite root charges of the actual
sites and the actual whole-plane signed trace estimates. Only the local
core control and the finite-age measure inequality enter here. -/
def highSiteEstimates_of_actual_unit_sites (B : GeneratorBounds t) (H : UnitSiteEstimates B)
    (hSite : ∀ᶠ k in atTop, ∀ n ∈ widthSites (layout (roundedNodeHeight t) 1) k,
      coreRate*(oldPlaneLaw (stage B 1 n) ((tree t 1).site n).placement projectedCore).toReal ≤
        physicalSiteDecrease H n)
    (hAge : ∀ᶠ k in atTop,
      (∑ j ∈ range 8192, horizontalRootMeasure (mixedGraft B 1)
        (actualMixedWidthLag B 1 k j)) ≤
        ENNReal.ofReal (Certificate.groupAge : ℝ)*preGroupCoreMass B k +
        ENNReal.ofReal (Certificate.actualAge : ℝ)*serialCoreMass B k +
        8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B 1 k) :
    HighSiteEstimates B where
  groupCore := preGroupCoreMass B
  actualCore := serialCoreMass B
  group_finite := preGroupCoreMass_ne_top B
  actual_finite := serialCoreMass_ne_top B
  decrease := physicalWidthDecrease H
  group_decrease := hSite.mono fun k hk =>
    (physicalWidthDecrease_controls_actual_cores B H coreRate_pos.le k hk).1
  actual_decrease := hSite.mono fun k hk =>
    (physicalWidthDecrease_controls_actual_cores B H coreRate_pos.le k hk).2
  finite_age := hAge
  stage_allowance := 0
  stage_entropy := Eventually.of_forall fun m => by
    simpa only [zero_sub] using actual_stage_entropy_of_unit_site_estimates B H m

end
end ABG4.SerialCoreRenewal
