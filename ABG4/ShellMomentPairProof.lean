module

public import ABG4.ShellMomentPairReplay
public import ABG4.FixedHessianReplay
public import ABG4.RowReplayPairTileData

@[expose] public section

namespace ABG4.ShellMomentPairProof
open Set Finset
open scoped ContDiff
open ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval ABG4.Periodic ABG4.ModalPartialJet
  ABG4.ImplicitJetInterval ABG4.DyadicInterval ABG4.FixedHessianReplay ABG4.ShellMomentPairReplay

theorem center_inside_from_below (b : Bool) : (q48 (proposal b).lo:ℝ) ≤ q48 (proposal b).z := by
  apply Rat.cast_le.mpr
  cases b <;> decide +kernel

def upperNegative : Option (Fixed precision × Fixed precision) → Bool
  | some (U,V) => decide (U.hi < 0 ∧ V.hi < 0)
  | none => false

/-- With one-unit wider center proposals, account for both the value and
weighted increment terms in the centered tile enclosure. -/
def tileMargin (B : Box) : Box := B.widen (q48 2)

def factoredTileModel (b : Bool) (a : Index) : Box :=
  (proposal b).tileRaw precision (factoredCenterCache b) (E b) a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem factored_tile_checks (b : Bool) :
    ∀ t ∈ tileData b, covers (tileMargin t.2) (factoredTileModel b t.1) := by
  cases b <;> decide +kernel

def factoredTileTable (b : Bool) : List (Index × Box) :=
  (tileData b).map fun t => (t.1,tileMargin t.2)

def factoredTileCache (b : Bool) : Index → Box :=
  RowReplayPair.cache (factoredTileTable b) (factoredTileModel b)

theorem factoredTileCache_covers (b : Bool) (a : Index) :
    covers (factoredTileCache b a) (factoredTileModel b a) := by
  apply cache_covers
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact factored_tile_checks b r hr

theorem factoredTileCache_sound (b : Bool) (a : Index) {q : Phase} {z : ℝ}
    (hq : q ∈ (proposal b).phaseCell) (hz : (proposal b).height.Has z) :
    (factoredTileCache b a).Has (raw a q z) :=
  covers_sound (factoredTileCache_covers b a)
    ((proposal b).tileRaw_sound precision (factoredCenterCache b) (factoredCenterCache_sound b)
      (E b) (E_sound b) (center_inside_from_below b) a hq hz)

def tileEnd (b : Bool) (z : ℤ) : Box :=
  (proposal b).rawBox precision (factoredCenterCache b) (E b) zero
    phaseIncrement phaseIncrement (point (q48 z))

def midEnd (b : Bool) (z : ℤ) : Box :=
  (proposal b).rawBox precision (factoredCenterCache b) (E b) zero
    (point 0) (point 0) (point (q48 z))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem factored_tile_signs (b : Bool) :
    (tileEnd b (proposal b).lo).hi < 0 ∧ 0 < (tileEnd b (proposal b).hi).lo := by
  cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem factored_midpoint_signs (b : Bool) :
    (midEnd b (proposal b).mlo).hi < 0 ∧ 0 < (midEnd b (proposal b).mhi).lo := by
  cases b <;> decide +kernel

theorem factored_slab (b : Bool) :
    Slab (proposal b).phaseCell (q48 (proposal b).lo) (q48 (proposal b).hi) (2/5) := by
  have h₀ : (proposal b).lo ≤ (proposal b).z := by cases b <;> decide +kernel
  have h₁ : (proposal b).lo < (proposal b).hi := by cases b <;> decide +kernel
  have h₂ : (2/5:ℚ) ≤ (factoredTileCache b eZ).lo := by
    cases b <;> decide +kernel
  have h := (proposal b).checkedSlab precision (factoredCenterCache b) (factoredCenterCache_sound b)
    (E b) (E_sound b) h₀ h₁ (2/5) (by decide +kernel)
    (factored_tile_signs b).1 (factored_tile_signs b).2 (h₂.trans (factoredTileCache_covers b eZ).1)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem factored_midpoint (b : Bool) {t : ℝ} (ht : (proposal b).height.Has t)
    (hz : G (gridCenter (proposal b).i (proposal b).j) t = 0) : (proposal b).midpoint.Has t := by
  have hL : (proposal b).height.Has (q48 (proposal b).mlo) := by
    constructor <;> apply Rat.cast_le.mpr <;> cases b <;> decide +kernel
  have hU : (proposal b).height.Has (q48 (proposal b).mhi) := by
    constructor <;> apply Rat.cast_le.mpr <;> cases b <;> decide +kernel
  exact (proposal b).checkedMidpoint precision (factoredCenterCache b) (factoredCenterCache_sound b)
    (E b) (E_sound b) (center_inside_from_below b) (factored_slab b) ht hz hL hU
    (factored_midpoint_signs b).1 (factored_midpoint_signs b).2

/-- The midpoint roots exist in the tight dyadic brackets. -/
theorem factored_midpoint_exists (b : Bool) :
    ∃ t, (proposal b).midpoint.Has t ∧
      G (gridCenter (proposal b).i (proposal b).j) t = 0 := by
  have hq : gridCenter (proposal b).i (proposal b).j ∈ (proposal b).phaseCell := by
    have h : (0 : ℝ) ∈ Icc (-halfWidth) halfWidth :=
      ⟨by linarith [halfWidth_pos], halfWidth_pos.le⟩
    simpa [Proposal.phaseCell] using And.intro h h
  obtain ⟨t,ht,hG⟩ := (factored_slab b).exists_root hq
  exact ⟨t, factored_midpoint b (Ioo_subset_Icc_self ht) hG, hG⟩

/-- Both replayed slabs select the same root at every phase point of their
common edge. -/
theorem factored_common_crossing {q : Phase}
    (hq₀ : q ∈ (proposal false).phaseCell) (hq₁ : q ∈ (proposal true).phaseCell) :
    ∃ t, (proposal false).height.Has t ∧ (proposal true).height.Has t ∧ G q t = 0 := by
  have hOverlap : (Icc (q48 (proposal false).lo : ℝ) (q48 (proposal false).hi) ∩
      Icc (q48 (proposal true).lo : ℝ) (q48 (proposal true).hi)).Nonempty := by
    refine ⟨(q48 (proposal true).lo : ℝ), ⟨⟨?_,?_⟩,⟨le_rfl,?_⟩⟩⟩ <;>
      apply Rat.cast_le.mpr <;> decide +kernel
  obtain ⟨t,ht,hGt⟩ := (factored_slab false).exists_root hq₀
  obtain ⟨s,hs,hGs⟩ := (factored_slab true).exists_root hq₁
  have ht' : (proposal false).height.Has t := Ioo_subset_Icc_self ht
  have hs' : (proposal true).height.Has s := Ioo_subset_Icc_self hs
  have heq := (factored_slab false).agree (factored_slab true) hq₀ hq₁ hOverlap ht' hs' hGt hGs
  exact ⟨t, ht', heq.symm ▸ hs', hGt⟩

theorem factored_shared_crossing :
    ∃ t, (proposal false).height.Has t ∧ (proposal true).height.Has t ∧
      G (2 * halfWidth,halfWidth) t = 0 := by
  have hp : (2 * halfWidth,halfWidth) ∈ (proposal false).phaseCell ∩ (proposal true).phaseCell := by
    have ha := halfWidth_pos
    norm_num [Proposal.phaseCell, proposal, gridCenter, gridCut, Set.mem_Icc]
    repeat' constructor
    all_goals linarith
  exact factored_common_crossing hp.1 hp.2

def factoredHessians (b : Bool) : Option (Fixed precision × Fixed precision) :=
  hessians precision (-3) (-3) (factoredTileCache b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem factored_hessian_guard (b : Bool) :
    upperNegative (factoredHessians b) = true := by
  cases b <;> decide +kernel

theorem factored_actualHessian_negative (b : Bool) (e : Axis)
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hz : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ (proposal b).phaseCell) (hqz : (proposal b).height.Has (T q)) :
    iteratedDeriv 2 (fun s => H T (e.line q s)) 0 < 0 := by
  have hs := (factored_slab b).slope q hq _ hqz
  have hp : 0 < vertical (e.line q 0) (T (e.line q 0)) := by
    rw [Axis.line_zero]
    linarith
  have hR (a : Index) : (factoredTileCache b a).Has (raw a (e.line q 0) (T (e.line q 0))) := by
    simpa only [Axis.line_zero] using factoredTileCache_sound b a hq hqz
  have hg := factored_hessian_guard b
  cases hr : factoredHessians b with
  | none => simp [hr, upperNegative] at hg
  | some A =>
    have hneg : A.1.hi < 0 ∧ A.2.hi < 0 :=
      of_decide_eq_true (by simpa only [hr, upperNegative] using hg)
    have hb := H_line_fixed hT hz e q 0 hp precision (-3) (-3) (factoredTileCache b) hR hr
    have hn : (selectAxis A e).hi < 0 := by
      cases e
      · exact hneg.1
      · exact hneg.2
    have h₀ : ((selectAxis A e).hi : ℝ) < 0 := by exact_mod_cast hn
    apply (mul_lt_mul_iff_of_pos_right (denom_real_pos precision)).mp
    rw [zero_mul]
    exact hb.2.trans_lt h₀

end ABG4.ShellMomentPairProof
