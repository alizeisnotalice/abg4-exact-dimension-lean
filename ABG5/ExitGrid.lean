module

public import ABG5.Grid
public import Harmonic.EuclideanWiener
public import Harmonic.Exhaustion
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A fixed half-open grid tested against the ordinary finite-pole exit law. -/
def cellEvent {n : ℕ} (s : ℝ) (S : Finset (Grid n)) : Set (Ambient n) :=
  {x | cell s x.ofLp ∈ S}

theorem measurable_cellEvent {n : ℕ} (s : ℝ) (S : Finset (Grid n)) :
    MeasurableSet (cellEvent s S) := by
  have hm : Measurable (fun x : Ambient n => cell s x.ofLp) := .of_eval fun i =>
    Int.measurable_floor.comp ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.div_const s)
  exact S.finite_toSet.measurableSet.preimage hm

private theorem exit_event {n : ℕ} (pole : Ambient n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hf : ∀ᵐ w ∂euclideanWiener n pole, exitTime D w ≠ ⊤)
    (s : ℝ) (S : Finset (Grid n)) :
    harmonicMeasure D pole (cellEvent s S) =
      euclideanWiener n pole {w | cell s (exitPoint D w).ofLp ∈ S} := by
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hf]
  exact Measure.map_apply (measurable_exitPoint hD) (measurable_cellEvent s S)

/-- For an increasing exhaustion of a bounded open domain, concentration on a fixed
physical grid transfers from its genuine Wiener exit distribution uniformly to
*all* lists of at most k cells of sufficiently advanced approximants. -/
theorem harmonic_grid_exhaustion {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    (D : ℕ → Set (Ambient n)) (hOpen : ∀ j, IsOpen (D j)) (hMono : Monotone D)
    (hbd : Bornology.IsBounded (⋃ j, D j)) {s : ℝ} (hs : 0 < s) (k : ℕ)
    {m ε : ENNReal} (hε : 0 < ε)
    (hCon : ∀ T : Finset (Grid n), T.card ≤ k*3^n →
      harmonicMeasure (⋃ j, D j) pole (cellEvent s T) ≤ m) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid n), S.card ≤ k →
      harmonicMeasure (D j) pole (cellEvent s S) ≤ m+ε := by
  let W := euclideanWiener n pole
  let G := ⋃ j, D j
  have hfin := euclideanWiener_ae_finiteExit hn pole hbd
  have hc : TendstoInMeasure W (fun j => exitPoint (D j)) atTop (exitPoint G) :=
    tendstoInMeasure_of_tendsto_ae (fun j => (measurable_exitPoint (hOpen j)).aestronglyMeasurable)
      (hfin.mono (fun w hw => tendsto_exitPoint_iUnion hOpen hMono w hw))
  have hh := (tendstoInMeasure_iff_dist.mp hc s hs).eventually_lt_const hε
  filter_upwards [hh] with j hj S hS
  have hfinite : ∀ᵐ w ∂W, exitTime (D j) w ≠ ⊤ :=
    hfin.mono fun w hw => ne_top_of_le_ne_top hw (exitTime_mono_domain (subset_iUnion D j) w)
  rw [exit_event pole (hOpen j) hfinite s S]
  apply grid_transfer W hs (fun w => (exitPoint G w).ofLp) _ S hS
  · intro T hT
    rw [← exit_event pole (isOpen_iUnion hOpen) hfin s T]
    exact hCon T hT
  · apply le_trans (measure_mono (t := {w | s ≤ dist (exitPoint (D j) w) (exitPoint G w)}) ?_) hj.le
    intro w hw
    change s ≤ dist (exitPoint (D j) w) (exitPoint G w)
    by_contra! hm
    apply hw
    intro i
    have hp := PiLp.dist_apply_le (exitPoint G w) (exitPoint (D j) w) i
    rw [dist_comm (exitPoint G w) _] at hp
    exact (show |(exitPoint G w).ofLp i - (exitPoint (D j) w).ofLp i| ≤
      dist (exitPoint (D j) w) (exitPoint G w) by simpa only [Real.dist_eq] using hp).trans hm.le

end ABG5
