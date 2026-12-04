module

public import Harmonic.EuclideanWiener
public import Harmonic.Exhaustion
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
namespace ABG4
open Harmonic Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Bounded common enclosure and a marked interior pole survive outward
exhaustion. The connectedness proof uses the common pole. -/
theorem stage_union_domain (D : ℕ → Set (Ambient 3)) (pole : Ambient 3)
    (hOpen : ∀ j, IsOpen (D j)) (hconn : ∀ j, IsConnected (D j))
    (mono : Monotone D) (hp : pole ∈ D 0)
    (K : Set (Ambient 3)) (hb : Bornology.IsBounded K) (hK : ∀ j, D j ⊆ K) :
    IsOpen (⋃ j, D j) ∧ IsConnected (⋃ j, D j) ∧
    Bornology.IsBounded (⋃ j, D j) ∧ pole ∈ (⋃ j, D j) := by
  have hmem : pole ∈ ⋃ j, D j := mem_iUnion.mpr ⟨0,hp⟩
  have hi : pole ∈ ⋂ j, D j := mem_iInter.mpr fun j => mono (Nat.zero_le j) hp
  exact ⟨isOpen_iUnion hOpen, ⟨⟨pole,hmem⟩, isPreconnected_iUnion ⟨pole,hi⟩
    (fun j => (hconn j).isPreconnected)⟩, hb.subset (iUnion_subset hK), hmem⟩

/-- Exit mass in a fixed *ambient observation window* converges if the
limiting law gives its walls zero mass. Used for cylinder windows of
increasing physical stages with polar marked seams. -/
theorem actual_stage_window_convergence (D : ℕ → Set (Ambient 3)) (pole : Ambient 3)
    (hOpen : ∀ j, IsOpen (D j)) (mono : Monotone D)
    (hb : Bornology.IsBounded (⋃ j, D j)) (window : Set (Ambient 3))
    (hw : harmonicMeasure (⋃ j, D j) pole (frontier window) = 0) :
    Tendsto (fun j => harmonicMeasure (D j) pole window) atTop
      (𝓝 (harmonicMeasure (⋃ j, D j) pole window)) := by
  let P (j : ℕ) : ProbabilityMeasure (Ambient 3) :=
    ⟨_, harmonicMeasure_isProbabilityMeasure (by decide) pole (hOpen j)
      (hb.subset (subset_iUnion D j))⟩
  let Pinf : ProbabilityMeasure (Ambient 3) :=
    ⟨_, harmonicMeasure_isProbabilityMeasure (by decide) pole (isOpen_iUnion hOpen) hb⟩
  have h : Tendsto P atTop (𝓝 Pinf) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa [P, Pinf, harmonicMeasure_eq_firstExitLaw] using tendsto_integral_firstExitLaw_iUnion hOpen mono (euclideanWiener 3 pole)
      (euclideanWiener_ae_finiteExit (by decide) pole hb) f
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hw

end ABG4
