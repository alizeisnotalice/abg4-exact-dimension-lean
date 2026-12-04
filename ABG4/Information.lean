module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section

namespace ABG4
open MeasureTheory Finset

noncomputable def conditionalWeight {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (parent child : Set X) : ℝ := μ.real child / μ.real parent

/-- Information increments telescope for the genuine cylinder probabilities
of a finite measure, independently of any Markov or product assumption. -/
theorem conditional_information_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : ℕ → Set X) (h : ∀ n, 0 < μ.real (K n))
    (N : ℕ) : ∑ j ∈ range N, -Real.log (conditionalWeight μ (K j) (K (j+1))) =
      -Real.log (μ.real (K N)) + Real.log (μ.real (K 0)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, conditionalWeight, Real.log_div (h (n+1)).ne' (h n).ne']
    ring

theorem conditionalWeight_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {P C : Set X}
    (parentPositive : 0 < μ.real P) (h : C ≤ᵐ[μ] P) : conditionalWeight μ P C ≤ 1 := by
  exact (div_le_one parentPositive).2 (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h))

/-- Finite partition weights are normalized by the actual parent mass. -/
theorem conditionalWeight_sum {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {P : Set X} (S : Finset ι) (C : ι → Set X)
    (hP : 0 < μ.real P) (hPartition : ∑ i ∈ S, μ.real (C i) = μ.real P) :
    ∑ i ∈ S, conditionalWeight μ P (C i) = 1 := by
  simp only [conditionalWeight, ← sum_div, hPartition, div_self hP.ne']

end ABG4
