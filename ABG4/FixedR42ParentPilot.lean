module

public import ABG4.FixedR42ParentPilotCheckpoints
public import ABG4.FixedR42MixedBudget
public import ABG4.FixedR42EntropyFirstMidpoints
public import ABG4.FixedRow256Group0

@[expose] public section
namespace ABG4.FixedR42ParentPilot

open Set
open scoped ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent ABG4.FixedExprCertificate
  ABG4.FixedR42MixedBudget ABG4.FixedR42RowCache ABG4.FixedR42Row ABG4.FixedR42Entropy
  ABG4.FixedRow256 ABG4.Periodic ABG4.MaterializedPhase256 ABG4.RowReplay

set_option maxRecDepth 30000

set_option maxHeartbeats 0 in
set_option profiler true in
theorem parent_data : ParentData c0_0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option profiler true in
theorem parent_geometry : ParentGeometry c0_0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option profiler true in
theorem parent_raw : ParentRawGuard c0_0 raw0_0 := by decide +kernel

theorem parent_fourth : fourthFixed precision (parentRaw c0_0) = some fourth0_0 :=
  parentCache_eq parent_raw ▸ fourth_from_literal_raw

theorem actual_first_parent {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hz : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ parentCell c0_0.cell)
    (ht : T q ∈ Icc (q48 c0_0.cell.lo : ℝ) (q48 c0_0.cell.hi)) :
    fourth0_0.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
    fourth0_0.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) :=
  actual_parent_fourth c0_0 parent_data parent_geometry hT hz hq ht parent_fourth

namespace Fine

open ABG4.FixedR42EntropyCells

private theorem attach (c : Candidate) (hc : c ∈ chunk0) (B : Fixed precision)
    (hM : midpointDensity c = some B)
    (hcontain : c0_0.cell.lo ≤ c.cell.mlo ∧ c.cell.mhi ≤ c0_0.cell.hi) :
    PointGuard c c0_0 B := by
  have hg := geometry0 c hc
  exact ⟨input0 c hc, hg.1.1, hg.1.2.1, hg.2, hcontain.1,hcontain.2,
    midpointDensityFast_eq c ▸ hM⟩

set_option maxHeartbeats 0 in
theorem first_point : PointGuard FixedR42EntropyCells.c0_0 c0_0 box0_0.midpoint :=
  attach _ (by apply List.mem_cons_self) _ midpoint0 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem second_point : PointGuard c0_1 c0_0 box0_1.midpoint :=
  attach _ (by apply List.mem_cons_of_mem; apply List.mem_cons_self) _ midpoint1 (by decide +kernel)

end Fine

end ABG4.FixedR42ParentPilot
