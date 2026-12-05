import ABG4.ShellMomentPairProof
import ABG4.SparseShellMoment
import ABG4.FixedCharacterGrid
import ABG4.FixedPeriodicSums
import ABG4.PeriodicPeano4

#print axioms ABG4.QuantizedHeightExp.fromBin_sound
#print axioms ABG4.QuantizedHeightExp.quantizedExp_sound
#print axioms ABG4.QuantizedHeightExpPair.center_exp_checks
#print axioms ABG4.QuantizedHeightExpPair.lower_exp_checks
#print axioms ABG4.FixedCharacterTable.tableBlock_sound
#print axioms ABG4.FixedCharacterTable.table_sound
#print axioms ABG4.FixedCharacterPair.anchor_replayed
#print axioms ABG4.FixedCharacterPair.powered_cos_checks
#print axioms ABG4.FixedCharacterPair.powered_sin_checks
#print axioms ABG4.FixedCharacterGrid.entry_sound
#print axioms ABG4.FixedCharacterGrid.gridMoment_sound
#print axioms ABG4.ShellMomentReplay.raw_eq_moment_factorization
#print axioms ABG4.ShellMomentReplay.fixedJoin_sound
#print axioms ABG4.ResiduePhaseSum.masked_grid_transform
#print axioms ABG4.ResiduePhaseSum.raw_grid_eq_sparse_list
#print axioms ABG4.SparseShellMoment.moment_eq_sparse
#print axioms ABG4.SparseShellMoment.sparseFixedMoment_sound
#print axioms ABG4.ShellMomentPairReplay.moment_table_checks
#print axioms ABG4.ShellMomentPairReplay.height_factor_table_checks
#print axioms ABG4.ShellMomentPairReplay.factored_center_cache_checks
#print axioms ABG4.ShellMomentPairReplay.factoredCenterCache_sound
#print axioms ABG4.ShellMomentPairProof.factored_slab
#print axioms ABG4.ShellMomentPairProof.factored_midpoint_exists
#print axioms ABG4.ShellMomentPairProof.factored_common_crossing
#print axioms ABG4.ShellMomentPairProof.factored_shared_crossing
#print axioms ABG4.ShellMomentPairProof.factored_hessian_guard
#print axioms ABG4.ShellMomentPairProof.factored_actualHessian_negative
#print axioms ABG4.FixedHessianReplay.H_line_fixed
#print axioms ABG4.FixedPeriodicSums.upper_append
#print axioms ABG4.FixedPeriodicSums.upper_grid_from_rows
#print axioms ABG4.FixedPeriodicSums.upper_grid_mean
#print axioms ABG4.FixedPeriodicSums.entropy_from_integer_rows
#print axioms ABG4.periodicMidpointAbs

-- Report the exact fixed-point table size and the largest integer endpoint
-- gap in either component. The enclosure proof is entry_sound above.
#eval (ABG4.FixedCharacterGrid.table.size,
  ABG4.FixedCharacterGrid.table.foldl
    (fun width B => max width (max (B.re.hi - B.re.lo) (B.im.hi - B.im.lo))) (0 : Int))
