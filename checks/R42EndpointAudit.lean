import ABG4.R42QuarterFinal

open Filter Harmonic MeasureTheory Set
open scoped ENNReal Topology

namespace ABG4.ReleaseAudit

theorem actual_first_exit_law :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧
      Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
      let μ := firstExitLaw D (euclideanWiener 3 0)
      IsProbabilityMeasure μ ∧
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2 + 21667200125 / 953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2 + 21667200125 / 953884995657993) := by
  obtain ⟨D, hOpen, hConnected, hBounded, hPole, hFrontier, hLocal, hUpper⟩ :=
    ABG4.R42QuarterFinal.exact_dimension
  refine ⟨D, hOpen, hConnected, hBounded, hPole, ?_⟩
  simp only [← harmonicMeasure_eq_firstExitLaw]
  exact ⟨harmonicMeasure_isProbabilityMeasure (by decide) 0 hOpen hBounded,
    hFrontier, hLocal, hUpper⟩

theorem positive_gain : (0 : ℝ) < 21667200125 / 953884995657993 := by
  norm_num

#print axioms ABG4.R42QuarterFinal.numerical
#print axioms ABG4.R42QuarterFinal.exact_dimension
#print axioms ABG4.R42QuarterFinal.generator_and_high_sites
#print axioms actual_first_exit_law
#print axioms positive_gain

end ABG4.ReleaseAudit
