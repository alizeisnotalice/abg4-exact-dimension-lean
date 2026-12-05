import ABG4.FixedHessianReplayPair

namespace ABG4.FixedHessianReplayBenchmark

open ABG4.ImplicitJetInterval

set_option profiler true in
set_option profiler.threshold 100 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem fixedGuards (b : Bool) :
    FixedHessianReplayPair.upperNegative (FixedHessianReplayPair.result b) = true := by
  cases b <;> decide +kernel

set_option profiler true in
set_option profiler.threshold 100 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem expressionGuards (b : Bool) (e : Axis) :
    RowReplayPair.upperNegative (RowReplayPair.hessianResult b e) = true := by
  cases b <;> cases e <;> decide +kernel

#print axioms FixedHessianReplay.H_line_fixed
#print axioms FixedHessianReplayPair.hessian_guard_checks
#print axioms FixedHessianReplayPair.actualHessian_negative
#print axioms fixedGuards
#print axioms expressionGuards

#eval [false, true].map FixedHessianReplayPair.result

end ABG4.FixedHessianReplayBenchmark
