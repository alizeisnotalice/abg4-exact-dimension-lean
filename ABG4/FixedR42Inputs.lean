module

public import ABG4.FixedR42InputData

@[expose] public section
namespace ABG4.FixedR42Inputs
open ABG4.DyadicInterval ABG4.ModalPartialJet ABG4.Periodic ABG4.RealInterval
  ABG4.PeriodicInterval ABG4.QuantizedHeightExp ABG4.RowReplay

theorem shellList_eq : shellList.toFinset = shells := by decide +kernel
theorem shellList_nodup : shellList.Nodup := by decide +kernel
theorem mem_shellList {m : ℕ} : m ∈ shellList ↔ m ∈ shells := by
  rw [← shellList_eq, List.mem_toFinset]

theorem modeList_checked : ∀ m ∈ shellList,
    (modeList m).toFinset = modes m ∧ (modeList m).Nodup := by decide +kernel

theorem list_sum_eq_finset {α A : Type*} [DecidableEq α] [AddCommMonoid A]
    (L : List α) (h : L.Nodup) (f : α → A) :
    (L.map f).sum = ∑ i ∈ L.toFinset, f i := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have H := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa only [List.mem_toFinset] using H.1), ← ih H.2]

theorem modeList_sum {A : Type*} [AddCommMonoid A] {m : ℕ} (hm : m ∈ shellList)
    (f : (ℤ×ℤ) → A) : ((modeList m).map f).sum = ∑ k ∈ modes m, f k := by
  rw [list_sum_eq_finset _ (modeList_checked m hm).2, (modeList_checked m hm).1]

theorem shellList_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (shellList.map f).sum = ∑ m ∈ shells, f m := by
  rw [list_sum_eq_finset _ shellList_nodup, shellList_eq]

set_option maxRecDepth 18000 in
theorem rates_checked : ∀ m ∈ shellList, rateInput m = ABG4.SlopeBlockReplay.rateBox m := by
  decide +kernel

theorem rate_sound {m : ℕ} (hm : m ∈ shellList) : (rateInput m).Has (rate m) :=
  (rates_checked m hm).symm ▸ ABG4.SlopeBlockReplay.rateBox_sound m

theorem weights_checked : ∀ m ∈ shellList, weightInput m = fixedPoint precision (weightQ m) := by
  decide +kernel

theorem weight_sound {m : ℕ} (hm : m ∈ shellList) : (weightInput m).Has (weight m) := by
  rw [weights_checked m hm, ← weightQ_eq]
  exact fixedPoint_sound _ _

theorem coefficient_checked : ∀ k ∈ List.range 8,
    shortCoefficient k = fixedPoint precision (expCoeff k) := by decide +kernel

theorem margin_checked :
    shortMargin = fromBox precision ⟨-shortError,shortError⟩ := by decide +kernel

theorem horner_eq_on {p : ℕ} (I : Fixed p) (c d : ℕ → Fixed p) (n : ℕ)
    (h : ∀ k < n, c k = d k) : horner I c n = horner I d n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    rw [DyadicInterval.horner, DyadicInterval.horner, h 0 (by omega)]
    rw [ih _ _ (fun k hk => h (k+1) (by omega))]

def short (I : Fixed precision) : Fixed precision :=
  (horner I shortCoefficient 8).add shortMargin

theorem short_eq (I : Fixed precision) : short I = shortExp I := by
  unfold short shortExp widen fixedPoly
  rw [margin_checked, horner_eq_on I shortCoefficient _ 8]
  exact fun k hk => coefficient_checked k (List.mem_range.mpr hk)

theorem short_sound {I : Fixed precision} {x : ℝ} (hx : I.Has x) (h : |x| ≤ 1/128) :
    (short I).Has (Real.exp x) := short_eq I ▸ shortExp_sound hx h

set_option maxRecDepth 16000 in
theorem unit_checked : ∀ m ∈ shellList, unitInput m = unitDecay (rateInput m) := by
  decide +kernel

theorem unit_sound {m : ℕ} (hm : m ∈ shellList) :
    (unitInput m).Has (Real.exp (rate m/1024)) := by
  rw [unit_checked m hm]
  exact unitDecay_sound (rate_sound hm) (ABG4.SlopeBlockReplay.shell_rate_bound (mem_shellList.mp hm))

def exact48 (z : ℤ) : Fixed precision := ⟨z*4294967296,z*4294967296⟩

theorem exact48_sound (z : ℤ) : (exact48 z).Has (q48 z : ℝ) := by
  have eq : (z:ℝ)*4294967296 = (q48 z : ℝ)*(denom precision : ℝ) := by
    unfold q48
    push_cast
    norm_num [denom]
    ring
  simp only [exact48, Fixed.Has, Int.cast_mul, Int.cast_ofNat, eq, le_refl, and_self]

def stepCount (z : ℤ) : ℕ := (z / 274877906944).toNat

def stepRemainder (z : ℤ) : ℤ := z % 274877906944

theorem stepRemainder_bounds (z : ℤ) : 0 ≤ stepRemainder z ∧ stepRemainder z < 274877906944 :=
  ⟨Int.emod_nonneg z (by decide),Int.emod_lt_of_pos z (by decide)⟩

theorem stepCount_split {z : ℤ} (hz : 0 ≤ z) :
    (q48 z : ℝ) = (stepCount z : ℝ)/1024 + q48 (stepRemainder z) := by
  have hd : 0 ≤ z / 274877906944 := Int.ediv_nonneg hz (by decide)
  have h := Int.emod_add_mul_ediv z 274877906944
  have hr : (stepRemainder z : ℝ) + 274877906944*(stepCount z : ℝ) = (z:ℝ) := by
    unfold stepRemainder stepCount
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hd]
    exact_mod_cast h
  simp only [q48, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  linarith only [hr]

def decay (z : ℤ) (m : ℕ) : Fixed precision :=
  (fastPow (unitInput m) (stepCount z)).mul
    (short ((rateInput m).mul (exact48 (stepRemainder z))))

theorem decay_sound {z : ℤ} (hz : 0 ≤ z) {m : ℕ} (hm : m ∈ shellList) :
    (decay z m).Has (Real.exp (rate m*(q48 z : ℝ))) := by
  have hs := stepRemainder_bounds z
  have hlow : 0 ≤ (q48 (stepRemainder z) : ℝ) := by
    simp only [q48, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg (by exact_mod_cast hs.1) (by positivity)
  have hhigh : (q48 (stepRemainder z) : ℝ) ≤ 1/1024 := by
    have hb : (stepRemainder z : ℝ) < 274877906944 := by exact_mod_cast hs.2
    simp only [q48, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    linarith only [hb]
  have hr := ABG4.SlopeBlockReplay.shell_rate_bound (mem_shellList.mp hm)
  have harg : |rate m*(q48 (stepRemainder z) : ℝ)| ≤ 1/128 := by
    rw [abs_mul, abs_of_nonneg hlow]
    linarith only [mul_le_mul hr hhigh hlow (by norm_num : (0:ℝ) ≤ 8)]
  have hbase := fastPow_sound (unit_sound hm) (stepCount z)
  have hlocal := short_sound (Fixed.mul_sound (rate_sound hm)
    (exact48_sound (stepRemainder z))) harg
  rw [stepCount_split hz, mul_add, Real.exp_add]
  have heq : Real.exp (rate m*((stepCount z : ℝ)/1024)) =
      (Real.exp (rate m/1024))^(stepCount z) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact Fixed.mul_sound hbase hlocal

end ABG4.FixedR42Inputs
