module

public import ABG4.PeriodicGenerator
public import ABG4.DyadicInterval

@[expose] public section

namespace ABG4.PhaseTable
open ABG4.RealInterval ABG4.DyadicInterval ABG4.Periodic

/-- Grid indices use y first and x second, as in Periodic.gridCenter. -/
def rawIndex (i j : ℕ) (k : ℤ × ℤ) : ℤ :=
  k.1*(2*(j:ℤ)+1)+k.2*(2*(i:ℤ)+1)

/-- The same 2048 possible arguments serve all cells and modes. -/
def centered (n : ℤ) : ℤ :=
  let residue := n % 2048
  if residue ≤ 1024 then residue else residue-2048

def shift (n : ℤ) : ℤ :=
  n / 2048 + if n % 2048 ≤ 1024 then 0 else 1

theorem centered_bounds (n : ℤ) : -1024 ≤ centered n ∧ centered n ≤ 1024 := by
  dsimp [centered]
  split_ifs <;> omega

theorem centered_add_shift (n : ℤ) : centered n + 2048*shift n = n := by
  dsimp [centered, shift]
  have h := Int.mul_ediv_add_emod n 2048
  split_ifs <;> omega

def angleBox (n : ℤ) : Box :=
  let q : ℚ := (n:ℚ)/1024
  if 0 ≤ n then ⟨q*piBox.lo,q*piBox.hi⟩ else ⟨q*piBox.hi,q*piBox.lo⟩

theorem angleBox_sound (n : ℤ) : (angleBox n).Has ((n:ℝ)*Real.pi/1024) := by
  unfold angleBox
  split
  · rename_i hn
    have hq : 0 ≤ (n:ℝ)/1024 := div_nonneg (by exact_mod_cast hn) (by norm_num)
    have H : ((n:ℝ)/1024)*(piBox.lo:ℝ) ≤ ((n:ℝ)/1024)*Real.pi ∧
        ((n:ℝ)/1024)*Real.pi ≤ ((n:ℝ)/1024)*(piBox.hi:ℝ) :=
      ⟨mul_le_mul_of_nonneg_left piBox_sound.1 hq,
        mul_le_mul_of_nonneg_left piBox_sound.2 hq⟩
    simpa only [Box.Has, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
      div_mul_eq_mul_div] using H
  · rename_i hn
    have hq : (n:ℝ)/1024 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast le_of_not_ge hn) (by norm_num)
    have H : ((n:ℝ)/1024)*(piBox.hi:ℝ) ≤ ((n:ℝ)/1024)*Real.pi ∧
        ((n:ℝ)/1024)*Real.pi ≤ ((n:ℝ)/1024)*(piBox.lo:ℝ) :=
      ⟨mul_le_mul_of_nonpos_left piBox_sound.2 hq,
        mul_le_mul_of_nonpos_left piBox_sound.1 hq⟩
    simpa only [Box.Has, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
      div_mul_eq_mul_div] using H

theorem angleBox_endpoints {n : ℤ} (h₀ : -1024 ≤ n) (h₁ : n ≤ 1024) :
    |(angleBox n).lo| ≤ 4 ∧ |(angleBox n).hi| ≤ 4 := by
  let q : ℚ := (n:ℚ)/1024
  have hq : |q| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by norm_num; exact_mod_cast h₀),
      (div_le_iff₀ (by norm_num)).mpr (by norm_num; exact_mod_cast h₁)⟩
  have hL : |piBox.lo| ≤ 4 := by norm_num [piBox]
  have hU : |piBox.hi| ≤ 4 := by norm_num [piBox]
  have B (x : ℚ) (hx : |x| ≤ 4) : |q*x| ≤ 4 := by
    rw [abs_mul]
    have H := mul_le_mul hq hx (abs_nonneg x) (by norm_num : (0:ℚ) ≤ 1)
    simpa only [one_mul] using H
  unfold angleBox
  split
  · exact ⟨B _ hL, B _ hU⟩
  · exact ⟨B _ hU, B _ hL⟩

private theorem angleMeshBound (p : ℕ) {n : ℤ} (hl : -1024 ≤ n) (hu : n ≤ 1024) :
    absMax (fromBox p (angleBox n)) ≤ 4*denom p := by
  have HS : scale p = (denom p:ℚ) := by simp [scale, denom]
  have hS : 0 ≤ scale p := by unfold scale; positivity
  have H := angleBox_endpoints hl hu
  have lo (r : ℚ) (hr : -4 ≤ r) : -4*denom p ≤ ⌊r*scale p⌋ := by
    apply Int.le_floor.mpr
    push_cast
    rw [← HS]
    exact mul_le_mul_of_nonneg_right hr hS
  have hi (r : ℚ) (hr : r ≤ 4) : ⌈r*scale p⌉ ≤ 4*denom p := by
    apply Int.ceil_le.mpr
    push_cast
    rw [← HS]
    exact mul_le_mul_of_nonneg_right hr hS
  change max |⌊(angleBox n).lo*scale p⌋| |⌈(angleBox n).hi*scale p⌉| ≤ _
  apply max_le
  · rw [abs_le, ← neg_mul]
    exact ⟨lo _ (abs_le.mp H.1).1, (Int.floor_le_ceil _).trans (hi _ (abs_le.mp H.1).2)⟩
  · rw [abs_le, ← neg_mul]
    exact ⟨(lo _ (abs_le.mp H.2).1).trans (Int.floor_le_ceil _), hi _ (abs_le.mp H.2).2⟩

def cosineAt (p : ℕ) (n : ℤ) : Fixed p := cosFixed p (fromBox p (angleBox (centered n)))
def sineAt (p : ℕ) (n : ℤ) : Fixed p := sinFixed p (fromBox p (angleBox (centered n)))

theorem cosineAt_sound (p : ℕ) (n : ℤ) : (cosineAt p n).Has (Real.cos ((n:ℝ)*Real.pi/1024)) := by
  have E : (n:ℝ)*Real.pi/1024 =
      (centered n:ℝ)*Real.pi/1024 + (shift n:ℝ)*(2*Real.pi) := by
    have H : (centered n:ℝ)+2048*(shift n:ℝ) = n := by exact_mod_cast centered_add_shift n
    rw [← H]
    ring
  rw [E, Real.cos_add_int_mul_two_pi]
  exact cosFixed_sound (fromBox_sound p (angleBox_sound (centered n)))
    (angleMeshBound p (centered_bounds n).1 (centered_bounds n).2)

theorem sineAt_sound (p : ℕ) (n : ℤ) : (sineAt p n).Has (Real.sin ((n:ℝ)*Real.pi/1024)) := by
  have E : (n:ℝ)*Real.pi/1024 =
      (centered n:ℝ)*Real.pi/1024 + (shift n:ℝ)*(2*Real.pi) := by
    have H : (centered n:ℝ)+2048*(shift n:ℝ) = n := by exact_mod_cast centered_add_shift n
    rw [← H]
    ring
  rw [E, Real.sin_add_int_mul_two_pi]
  exact sinFixed_sound (fromBox_sound p (angleBox_sound (centered n)))
    (angleMeshBound p (centered_bounds n).1 (centered_bounds n).2)

theorem gridAngle_eq (i j : ℕ) (k : ℤ × ℤ) :
    (rawIndex i j k:ℝ)*Real.pi/1024 =
      (k.1:ℝ)*(gridCenter i j).1+(k.2:ℝ)*(gridCenter i j).2 := by
  simp only [rawIndex, gridCenter, gridCut, halfWidth, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring

/-- The shared interval values enclose the exact trigonometric arguments used
by all grid midpoint mode sums. -/
theorem gridTrig_sound (p i j : ℕ) (k : ℤ × ℤ) :
    let x := (k.1:ℝ)*(gridCenter i j).1+(k.2:ℝ)*(gridCenter i j).2
    (cosineAt p (rawIndex i j k)).Has (Real.cos x) ∧
      (sineAt p (rawIndex i j k)).Has (Real.sin x) := by
  simp only [← gridAngle_eq]
  exact ⟨cosineAt_sound _ _, sineAt_sound _ _⟩

end ABG4.PhaseTable
