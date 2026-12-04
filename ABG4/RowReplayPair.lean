module

public import ABG4.RowReplayPairData

@[expose] public section
namespace ABG4.RowReplayPair

open Set Finset
open scoped ContDiff
open ABG4.RowReplay ABG4.RealInterval ABG4.Periodic ABG4.PeriodicInterval
  ABG4.ModalPartialJet ABG4.JetCellCertificate ABG4.ImplicitJetInterval

theorem cache_covers {α : Type} [DecidableEq α] (T : List (α × Box)) (B : α → Box)
    (hT : ∀ t ∈ T, covers t.2 (B t.1)) (k : α) : covers (cache T B k) (B k) := by
  unfold cache
  split
  · rename_i r h
    have he : r.1 = k :=
      of_decide_eq_true (List.find?_some (p := fun r : α × Box => decide (r.1 = k)) h)
    simpa only [he] using hT r (List.mem_of_find?_eq_some h)
  · exact ⟨le_rfl,le_rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem cosine_cache_checks : ∀ t ∈ cosData, covers t.2 (cosModel t.1) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sine_cache_checks : ∀ t ∈ sinData, covers t.2 (sinModel t.1) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem center_exp_checks (b : Bool) : ∀ t ∈ centerData b, covers t.2 (expModel (proposal b).z t.1) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem lower_exp_checks (b : Bool) : ∀ t ∈ lowerData b, covers t.2 (expModel (proposal b).lo t.1) := by
  cases b <;> decide +kernel

theorem center_exp_ok (b : Bool) : ExponentsOK precision (point (q48 (proposal b).z)) := by
  cases b <;> decide +kernel

theorem lower_exp_ok (b : Bool) : ExponentsOK precision (point (q48 (proposal b).lo)) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem center_jet_cache_checks (b : Bool) : ∀ t ∈ jetData b, covers t.2 (centerJet b t.1) := by
  cases b <;> decide +kernel

theorem expModel_sound (z : ℤ) (hE : ExponentsOK precision (point (q48 z))) (m : ℕ)
    (hm : m ∈ shells) : (expModel z m).Has (Real.exp (rate m*(q48 z:ℝ))) :=
  expBox_sound (expArg_sound (point_sound (q48 z)) precision m) precision (hE m hm)

theorem centerCache_sound (b : Bool) (a : Index) :
    (jetCache b a).Has (raw a (gridCenter (proposal b).i (proposal b).j) (q48 (proposal b).z)) := by
  let d := proposal b
  apply covers_sound (cache_covers (jetData b) (centerJet b) (center_jet_cache_checks b) a)
  unfold centerJet
  apply centerRawBoxWith_sound precision (point_sound (q48 d.z)) (E₀ b)
  · intro m hm
    exact covers_sound (cache_covers (centerData b) (expModel d.z) (center_exp_checks b) m)
      (expModel_sound d.z (center_exp_ok b) m hm)
  · intro m hm k hk
    let n := PhaseTable.rawIndex d.i d.j k
    have H := PhaseTable.gridTrig_sound precision d.i d.j k
    exact ⟨covers_sound (cache_covers cosData cosModel cosine_cache_checks n)
        (ABG4.DyadicInterval.Fixed.toBox_sound H.1),
      covers_sound (cache_covers sinData sinModel sine_cache_checks n)
        (ABG4.DyadicInterval.Fixed.toBox_sound H.2)⟩

theorem lowerCache_sound (b : Bool) (m : ℕ) (hm : m ∈ shells) :
    Real.exp (rate m*(q48 (proposal b).lo:ℝ)) ≤ (E b m : ℝ) :=
  (covers_sound (cache_covers (lowerData b) (expModel (proposal b).lo) (lower_exp_checks b) m)
    (expModel_sound (proposal b).lo (lower_exp_ok b) m hm)).2

end ABG4.RowReplayPair
