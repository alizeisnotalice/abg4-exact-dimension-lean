module

public import ABG4.RowReplayPairProof

@[expose] public section
namespace ABG4.RowReplayPair
open Set
open ABG4.RowReplay ABG4.RealInterval ABG4.Periodic

/-- The right edge midpoint of the first cell is also the left edge midpoint
of its horizontal neighbor. -/
theorem adjacent_phase_point :
    (2*halfWidth,halfWidth) ∈ (proposal false).phaseCell ∩ (proposal true).phaseCell := by
  have h := halfWidth_pos
  norm_num [Proposal.phaseCell, proposal, gridCenter, gridCut, Set.mem_Icc]
  repeat' constructor
  all_goals linarith

/-- Both midpoint crossings exist in their own certified slab and satisfy the
tighter replayed dyadic constraints. -/
theorem midpoint_exists_replayed (b : Bool) :
    ∃ t, (proposal b).midpoint.Has t ∧
      G (gridCenter (proposal b).i (proposal b).j) t = 0 := by
  have hq : gridCenter (proposal b).i (proposal b).j ∈ (proposal b).phaseCell := by
    have h : (0:ℝ) ∈ Icc (-halfWidth) halfWidth :=
      ⟨by linarith [halfWidth_pos],halfWidth_pos.le⟩
    simpa [Proposal.phaseCell] using And.intro h h
  obtain ⟨t, ht, hz⟩ := (slab_replayed b).exists_root hq
  exact ⟨t, midpoint_replayed b (Ioo_subset_Icc_self ht) hz, hz⟩

/-- At their common boundary the two replayed cells select the same actual
crossing. -/
theorem shared_crossing_replayed :
    ∃ t, (proposal false).height.Has t ∧ (proposal true).height.Has t ∧
      G (2*halfWidth,halfWidth) t = 0 := by
  obtain ⟨t,ht,hGt⟩ := (slab_replayed false).exists_root adjacent_phase_point.1
  obtain ⟨s,hs,hGs⟩ := (slab_replayed true).exists_root adjacent_phase_point.2
  have ht' : (proposal false).height.Has t := Ioo_subset_Icc_self ht
  have hs' : (proposal true).height.Has s := Ioo_subset_Icc_self hs
  have h := neighboring_roots_agree adjacent_phase_point.1 adjacent_phase_point.2 ht' hs' hGt hGs
  exact ⟨t,ht',h.symm ▸ hs',hGt⟩

end ABG4.RowReplayPair
