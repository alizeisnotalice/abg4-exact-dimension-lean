module

public import ABG4.ShellMomentPairData
public import ABG4.FixedCenterReplayPair
public import ABG4.FixedCharacterPair

@[expose] public section

namespace ABG4.ShellMomentPairReplay
open Finset
open ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval ABG4.DyadicInterval
  ABG4.Periodic ABG4.ModalPartialJet ABG4.PeriodicInterval ABG4.QuantizedHeightExpPair
  ABG4.ShellMomentReplay ABG4.ShellMomentPairModel
open ABG4.FixedCenterReplayPair (coverMargin)

/-- A cache entry may safely replace a smaller computed box. -/
theorem cache_covers {α : Type} [DecidableEq α] (T : List (α × Box)) (B : α → Box)
    (hT : ∀ t ∈ T, covers t.2 (B t.1)) (k : α) : covers (RowReplayPair.cache T B k) (B k) := by
  unfold RowReplayPair.cache
  split
  · rename_i r h
    have he : r.1 = k :=
      of_decide_eq_true (List.find?_some (p := fun r : α × Box => decide (r.1 = k)) h)
    simpa only [he] using hT r (List.mem_of_find?_eq_some h)
  · exact ⟨le_rfl,le_rfl⟩

theorem cosCache_sound (n : ℤ) : (cosCache n).Has (Real.cos (ABG4.ResiduePhaseSum.angle n)) := by
  unfold cosCache RowReplayPair.cache
  split
  · rename_i t ht
    have he : t.1 = n := of_decide_eq_true
      (List.find?_some (p := fun r : ℤ × Box => decide (r.1=n)) ht)
    have h := covers_sound (ABG4.FixedCharacterPair.powered_cos_checks t (List.mem_of_find?_eq_some ht))
      (ABG4.FixedCharacterPair.poweredCos_sound t.1)
    simpa only [he] using h
  · exact Fixed.toBox_sound (PhaseTable.cosineAt_sound precision n)

theorem sinCache_sound (n : ℤ) : (sinCache n).Has (Real.sin (ABG4.ResiduePhaseSum.angle n)) := by
  unfold sinCache RowReplayPair.cache
  split
  · rename_i t ht
    have he : t.1 = n := of_decide_eq_true
      (List.find?_some (p := fun r : ℤ × Box => decide (r.1=n)) ht)
    have h := covers_sound (ABG4.FixedCharacterPair.powered_sin_checks t (List.mem_of_find?_eq_some ht))
      (ABG4.FixedCharacterPair.poweredSin_sound t.1)
    simpa only [he] using h
  · exact Fixed.toBox_sound (PhaseTable.sineAt_sound precision n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem moment_table_checks (b : Bool) :
    ∀ m ∈ shells, ∀ t ∈ momentTable b m, t.2 = momentModel b (m,t.1) := by
  cases b <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem height_factor_table_checks (b : Bool) :
    ∀ m ∈ shells, ∀ t ∈ factorTable b m, t.2 = factorModel b (m,t.1) := by
  cases b <;> decide +kernel

def M (b : Bool) (m : ℕ) : HorizontalOrder → Fixed precision :=
  ShellMomentPairModel.cache (fun uv => momentModel b (m,uv)) (momentTable b m)

def F (b : Bool) (m : ℕ) : ℕ → Fixed precision :=
  ShellMomentPairModel.cache (fun n => factorModel b (m,n)) (factorTable b m)

theorem M_sound (b : Bool) (m : ℕ) (hm : m ∈ shells) (uv : HorizontalOrder) :
    (M b m uv).Has (moment m uv (gridCenter (proposal b).i (proposal b).j)) := by
  rw [M, cache_eq _ _ (moment_table_checks b m hm)]
  unfold momentModel
  apply fixedMoment_sound
  intro k _
  let d := proposal b
  let n := PhaseTable.rawIndex d.i d.j k
  have h := PhaseTable.gridAngle_eq d.i d.j k
  exact ⟨fromBox_sound precision (by
      simpa only [ABG4.ResiduePhaseSum.angle, n, h] using cosCache_sound n),
    fromBox_sound precision (by
      simpa only [ABG4.ResiduePhaseSum.angle, n, h] using sinCache_sound n)⟩

theorem center_height_nonneg (b : Bool) : 0 ≤ (proposal b).z := by cases b <;> decide

theorem lower_height_nonneg (b : Bool) : 0 ≤ (proposal b).lo := by cases b <;> decide

theorem E₀_sound (b : Bool) (m : ℕ) (hm : m ∈ shells) :
    (E₀ b m).Has (Real.exp (rate m*(q48 (proposal b).z:ℝ))) := by
  unfold E₀
  rw [show RowReplayPair.cache (centerData b) (expModel (proposal b).z) m =
      RowReplayPair.cache (centerData b) (quantizedModel (proposal b).z) m by
    unfold RowReplayPair.cache
    have hc : ((centerData b).find? (fun a => decide (a.1=m))).isSome := by
      cases b <;> simp [centerData, List.find?_isSome, shells] at hm ⊢ <;> aesop
    split
    · rfl
    · simp_all]
  exact covers_sound
    (cache_covers (centerData b) (quantizedModel (proposal b).z)
      (QuantizedHeightExpPair.center_exp_checks b) m)
    (quantizedModel_sound (center_height_nonneg b) m hm)

theorem E_sound (b : Bool) (m : ℕ) (hm : m ∈ shells) :
    Real.exp (rate m*(q48 (proposal b).lo:ℝ)) ≤ (E b m:ℝ) := by
  unfold E Eₗ
  rw [show RowReplayPair.cache (lowerData b) (expModel (proposal b).lo) m =
      RowReplayPair.cache (lowerData b) (quantizedModel (proposal b).lo) m by
    unfold RowReplayPair.cache
    have hc : ((lowerData b).find? (fun a => decide (a.1=m))).isSome := by
      cases b <;> simp [lowerData, List.find?_isSome, shells] at hm ⊢ <;> aesop
    split
    · rfl
    · simp_all]
  exact (covers_sound
    (cache_covers (lowerData b) (quantizedModel (proposal b).lo)
      (QuantizedHeightExpPair.lower_exp_checks b) m)
    (quantizedModel_sound (lower_height_nonneg b) m hm)).2

theorem F_sound (b : Bool) (m : ℕ) (hm : m ∈ shells) (n : ℕ) :
    (F b m n).Has (heightFactor m n (q48 (proposal b).z)) := by
  rw [F, cache_eq _ _ (height_factor_table_checks b m hm)]
  unfold factorModel
  exact fixedHeightFactor_sound _ _ _ _ _
    (by simpa only [weightQ_eq] using fixedPoint_sound precision (weightQ m))
    (fromBox_sound precision (E₀_sound b m hm)) (rateInput_sound m)

def factoredCenter (b : Bool) (a : Index) : Box :=
  (fixedJoin (point (q48 (proposal b).z)) (M b) (F b) a).toBox

theorem factoredCenter_sound (b : Bool) (a : Index) :
    (factoredCenter b a).Has (raw a (gridCenter (proposal b).i (proposal b).j) (q48 (proposal b).z)) :=
  Fixed.toBox_sound (fixedJoin_sound (point_sound (q48 (proposal b).z)) (M b) (F b) a
    (fun m hm => M_sound b m hm (a.u,a.v))
    (fun m hm => F_sound b m hm a.z))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem factored_center_cache_checks (b : Bool) :
    ∀ t ∈ jetData b, covers (coverMargin t.2) (factoredCenter b t.1) := by
  cases b <;> decide +kernel

def factoredCenterTable (b : Bool) : List (Index × Box) :=
  (jetData b).map fun t => (t.1,coverMargin t.2)

def factoredCenterCache (b : Bool) : Index → Box :=
  RowReplayPair.cache (factoredCenterTable b) (factoredCenter b)

theorem factoredCenterCache_sound (b : Bool) (a : Index) :
    (factoredCenterCache b a).Has (raw a (gridCenter (proposal b).i (proposal b).j) (q48 (proposal b).z)) := by
  apply covers_sound _ (factoredCenter_sound b a)
  apply cache_covers
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact factored_center_cache_checks b r hr

end ABG4.ShellMomentPairReplay
