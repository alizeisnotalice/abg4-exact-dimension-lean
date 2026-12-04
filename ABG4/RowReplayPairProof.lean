module

public import ABG4.RowReplayPair
public import ABG4.RowReplayPairTileData

@[expose] public section
namespace ABG4.RowReplayPair
open Set Finset
open scoped ContDiff
open ABG4.RowReplay ABG4.RealInterval ABG4.Periodic ABG4.ModalPartialJet ABG4.ImplicitJetInterval

def tileEndpoint (b : Bool) (z : ℤ) : Box :=
  (proposal b).rawBox precision (jetCache b) (E b) zero phaseIncrement phaseIncrement (point (q48 z))

def midEndpoint (b : Bool) (z : ℤ) : Box :=
  (proposal b).rawBox precision (jetCache b) (E b) zero (point 0) (point 0) (point (q48 z))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem tile_cache_checks (b : Bool) : ∀ t ∈ tileData b, covers t.2 (tileModel b t.1) := by
  cases b <;> decide +kernel

theorem center_inside_from_below (b : Bool) : (q48 (proposal b).lo:ℝ) ≤ q48 (proposal b).z := by
  apply Rat.cast_le.mpr
  cases b <;> decide +kernel

theorem tileCache_sound (b : Bool) (a : Index) {q : Phase} {z : ℝ}
    (hq : q ∈ (proposal b).phaseCell) (hz : (proposal b).height.Has z) :
    (tileCache b a).Has (raw a q z) :=
  covers_sound (cache_covers (tileData b) (tileModel b) (tile_cache_checks b) a)
    ((proposal b).tileRaw_sound precision (jetCache b) (centerCache_sound b) (E b)
      (lowerCache_sound b) (center_inside_from_below b) a hq hz)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem tile_sign_checks (b : Bool) :
    (tileEndpoint b (proposal b).lo).hi < 0 ∧ 0 < (tileEndpoint b (proposal b).hi).lo := by
  cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem midpoint_sign_checks (b : Bool) :
    (midEndpoint b (proposal b).mlo).hi < 0 ∧ 0 < (midEndpoint b (proposal b).mhi).lo := by
  cases b <;> decide +kernel

theorem slab_replayed (b : Bool) :
    Slab (proposal b).phaseCell (q48 (proposal b).lo) (q48 (proposal b).hi) (2/5) := by
  have h₀ : (proposal b).lo ≤ (proposal b).z := by cases b <;> decide +kernel
  have h₁ : (proposal b).lo < (proposal b).hi := by cases b <;> decide +kernel
  have h₂ : (2/5:ℚ) ≤ (tileCache b eZ).lo := by cases b <;> decide +kernel
  have h := (proposal b).checkedSlab precision (jetCache b) (centerCache_sound b) (E b)
    (lowerCache_sound b) h₀ h₁ (2/5) (by decide +kernel)
    (tile_sign_checks b).1 (tile_sign_checks b).2
    (h₂.trans (cache_covers (tileData b) (tileModel b) (tile_cache_checks b) eZ).1)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem midpoint_replayed (b : Bool) {t : ℝ} (ht : (proposal b).height.Has t)
    (hz : G (gridCenter (proposal b).i (proposal b).j) t = 0) : (proposal b).midpoint.Has t := by
  have hL : (proposal b).height.Has (q48 (proposal b).mlo) := by
    constructor <;> apply Rat.cast_le.mpr <;> cases b <;> decide +kernel
  have hU : (proposal b).height.Has (q48 (proposal b).mhi) := by
    constructor <;> apply Rat.cast_le.mpr <;> cases b <;> decide +kernel
  exact (proposal b).checkedMidpoint precision (jetCache b) (centerCache_sound b) (E b)
    (lowerCache_sound b) (center_inside_from_below b) (slab_replayed b) ht hz hL hU
    (midpoint_sign_checks b).1 (midpoint_sign_checks b).2

theorem slabs_overlap :
    (Icc (q48 (proposal false).lo:ℝ) (q48 (proposal false).hi) ∩
      Icc (q48 (proposal true).lo:ℝ) (q48 (proposal true).hi)).Nonempty := by
  refine ⟨(q48 (proposal true).lo:ℝ), ⟨⟨?_,?_⟩,⟨le_rfl,?_⟩⟩⟩ <;>
    apply Rat.cast_le.mpr <;> decide +kernel

theorem neighboring_roots_agree {q : Phase} (h₀ : q ∈ (proposal false).phaseCell)
    (h₁ : q ∈ (proposal true).phaseCell) {z₀ z₁ : ℝ}
    (hz₀ : (proposal false).height.Has z₀) (hz₁ : (proposal true).height.Has z₁)
    (hG₀ : G q z₀ = 0) (hG₁ : G q z₁ = 0) : z₀ = z₁ :=
  (slab_replayed false).agree (slab_replayed true) h₀ h₁ slabs_overlap hz₀ hz₁ hG₀ hG₁

def hessianResult (b : Bool) (e : Axis) : Option Box :=
  (hessianExpr e).evalBox precision (-3) (-3) (tileCache b)

def upperNegative : Option Box → Bool
  | some B => decide (B.hi < 0)
  | none => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem hessian_guard_checks (b : Bool) (e : Axis) : upperNegative (hessianResult b e) = true := by
  cases b <;> cases e <;> decide +kernel

theorem hessian_replayed (b : Bool) (e : Axis) :
    ∃ B, hessianResult b e = some B ∧ B.hi < 0 := by
  have h := hessian_guard_checks b e
  cases hB : hessianResult b e with
  | none => simp [hB, upperNegative] at h
  | some B => exact ⟨B,rfl,of_decide_eq_true (by simpa only [hB, upperNegative] using h)⟩

/-- Both signed second total phase derivatives are strictly negative throughout
each replayed slab along any C² zero branch in that slab. -/
theorem actualHessian_negative (b : Bool) (e : Axis)
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ (proposal b).phaseCell) (hz : (proposal b).height.Has (T q)) :
    iteratedDeriv 2 (fun s => H T (e.line q s)) 0 < 0 := by
  have hs := (slab_replayed b).slope q hq _ hz
  have hp : 0 < vertical (e.line q 0) (T (e.line q 0)) := by
    rw [Axis.line_zero]
    linarith
  obtain ⟨B,hB,hneg⟩ := hessian_replayed b e
  have hR (a : Index) (_ : a ∈ (hessianExpr e).inputs) :
      (tileCache b a).Has (raw a (e.line q 0) (T (e.line q 0))) := by
    simpa only [Axis.line_zero] using tileCache_sound b a hq hz
  exact (H_line_box hT hzero e q 0 hp precision (-3) (-3) (tileCache b) hR hB).2.trans_lt
    (by exact_mod_cast hneg)

end ABG4.RowReplayPair
