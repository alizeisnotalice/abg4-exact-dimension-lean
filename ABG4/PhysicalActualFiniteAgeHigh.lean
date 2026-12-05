module

public import ABG4.PhysicalActualFiniteAge
public import ABG4.PhysicalMixedFineCharge

@[expose] public section
namespace ABG4.PhysicalActualFiniteAgeHigh
open Set MeasureTheory Harmonic PhysicalStage PhysicalMixedLayout PhysicalMixedPreGroup
  PhysicalMixedLongWidth PhysicalMixedFiniteAge PhysicalMixedFineCharge PhysicalActualFiniteAge
  RoundedGenerator SixFaces PhysicalEdgeStrip WidthAgeFlux WidthAgeGeometry
open scoped ENNReal

/-- Low installations have no deep-age contribution. The actual charge
at each width only needs the sharp comparison for high installations. -/
theorem actual_mixed_finite_age_sum_of_high_deep_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ)
    (hFine : ∀ n ∈ widthSites (layout (roundedNodeHeight tapered) p) k,
      highLabel p ((tree tapered p).site n).generation →
      (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
        ENNReal.ofReal (Certificate.actualAge : ℝ)*
          oldPlaneLaw (fluidStage p (positiveProfile B) (tree tapered p).site n)
            ((tree tapered p).site n).placement projectedCore) :
    let W := widthSites (layout (roundedNodeHeight tapered) p) k
    (∑ j ∈ Finset.range 8192, horizontalRootMeasure (mixedGraft B p) (actualMixedWidthLag B p k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*
        (∑ n ∈ W, oldPlaneLaw (preGroupFluid B p k) ((tree tapered p).site n).placement projectedCore) +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*
        (∑ n ∈ W, oldPlaneLaw (fluidStage p (positiveProfile B) (tree tapered p).site n)
          ((tree tapered p).site n).placement projectedCore) +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k := by
  apply actual_mixed_finite_age_sum_of_deep_analytic_charge
  intro n hn
  by_cases h : highLabel p ((tree tapered p).site n).generation
  · exact hFine n hn h
  · simp only [deepPostAgeEvent_low_zero B p n _ h,Finset.sum_const_zero,zero_le]

end ABG4.PhysicalActualFiniteAgeHigh
