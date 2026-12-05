module

public import ABG4.FixedHessianReplay
public import ABG4.RowReplayPairGeometry

@[expose] public section

namespace ABG4.FixedHessianReplayPair

open scoped ContDiff
open ABG4.DyadicInterval ABG4.FixedHessianReplay ABG4.ImplicitJetInterval
  ABG4.ModalPartialJet ABG4.Periodic ABG4.RealInterval ABG4.RowReplayPair

def result (b : Bool) : Option (Fixed precision × Fixed precision) :=
  hessians precision (-3) (-3) (tileCache b)

def upperNegative : Option (Fixed precision × Fixed precision) → Bool
  | some (U, V) => decide (U.hi < 0 ∧ V.hi < 0)
  | none => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem hessian_guard_checks (b : Bool) : upperNegative (result b) = true := by
  cases b <;> decide +kernel

/-- Both coordinate Hessians are strictly negative throughout each of the
two audited slabs, using the successful fixed-point replay. -/
theorem actualHessian_negative (b : Bool) (e : Axis)
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ (proposal b).phaseCell) (hz : (proposal b).height.Has (T q)) :
    iteratedDeriv 2 (fun s => H T (e.line q s)) 0 < 0 := by
  have hs := (slab_replayed b).slope q hq _ hz
  have hp : 0 < vertical (e.line q 0) (T (e.line q 0)) := by
    rw [Axis.line_zero]
    linarith
  have hR (a : Index) : (tileCache b a).Has (raw a (e.line q 0) (T (e.line q 0))) := by
    simpa only [Axis.line_zero] using tileCache_sound b a hq hz
  have hg := hessian_guard_checks b
  cases hr : result b with
  | none => simp [hr, upperNegative] at hg
  | some A =>
    have hneg : A.1.hi < 0 ∧ A.2.hi < 0 :=
      of_decide_eq_true (by simpa only [hr, upperNegative] using hg)
    have hb := H_line_fixed hT hzero e q 0 hp precision (-3) (-3) (tileCache b) hR hr
    have he : (selectAxis A e).hi < 0 := by
      cases e
      · exact hneg.1
      · exact hneg.2
    have h₀ : ((selectAxis A e).hi : ℝ) < 0 := by exact_mod_cast he
    apply (mul_lt_mul_iff_of_pos_right (denom_real_pos precision)).mp
    rw [zero_mul]
    exact hb.2.trans_lt h₀

end ABG4.FixedHessianReplayPair
