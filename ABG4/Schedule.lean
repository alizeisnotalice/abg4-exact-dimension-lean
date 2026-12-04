module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace ABG4
open Filter
open scoped Topology
noncomputable section

/-- High-generation count at the beginning of the square epoch. -/
def quota (p : ℝ) (j : ℕ) : ℕ := ⌊p*(j:ℝ)^2⌋₊

/-- Each epoch places its high symbols first, then its low symbols. -/
def inEpoch (p : ℝ) (j i : ℕ) : ℕ := min (quota p j+i) (quota p (j+1))

def prefixCount (p : ℝ) (n : ℕ) : ℕ :=
  inEpoch p n.sqrt (n-n.sqrt^2)

theorem quota_steps {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (j : ℕ) :
    quota p j ≤ quota p (j+1) ∧ quota p (j+1) ≤ quota p j+(2*j+1) := by
  have a : (j:ℝ)^2 ≤ ((j:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  constructor
  · apply Nat.floor_mono
    push_cast
    exact mul_le_mul_of_nonneg_left a h₀
  · unfold quota
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by positivity)]
    push_cast
    have h := Nat.lt_floor_add_one (p*(j:ℝ)^2)
    have h' := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*(j:ℝ)+1)
    nlinarith

theorem epoch_join {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (j : ℕ) :
    inEpoch p j 0 = quota p j ∧ inEpoch p j (2*j+1) = quota p (j+1) := by
  obtain ⟨h,h'⟩ := quota_steps h₀ h₁ j
  simp [inEpoch, min_eq_left h, min_eq_right h']

theorem epoch_bit (p : ℝ) (j i : ℕ) :
    inEpoch p j (i+1) - inEpoch p j i =
    if quota p j+i < quota p (j+1) then 1 else 0 := by
  simp only [inEpoch, min_def]
  split_ifs <;> omega

private theorem sqrt_cofinal : Tendsto Nat.sqrt atTop atTop :=
  (show Monotone Nat.sqrt from fun _ _ h => Nat.sqrt_le_sqrt h).tendsto_atTop_atTop fun b => ⟨b^2, Nat.le_sqrt'.2 le_rfl⟩

theorem prefix_frequency {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    Tendsto (fun n : ℕ => (prefixCount p n : ℝ)/n) atTop (𝓝 p) := by
  have bound : ∀ᶠ n : ℕ in atTop,
      |(prefixCount p n:ℝ)/(n:ℝ)-p| ≤ 4 / (n.sqrt:ℝ) := by
    filter_upwards [sqrt_cofinal.eventually (eventually_ge_atTop 1)] with n hn
    let j := n.sqrt
    have hj : (1:ℝ) ≤ j := by exact_mod_cast hn
    have hn' : (j:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    have hn'' : (n:ℝ) < ((j:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
    have np : 0 < (n:ℝ) := by nlinarith
    have qp : quota p j ≤ prefixCount p n := le_min (Nat.le_add_right _ _) (quota_steps h₀ h₁ _).1
    have qr : prefixCount p n ≤ quota p (j+1) := min_le_right _ _
    have ql := Nat.lt_floor_add_one (p*(j:ℝ)^2)
    have qu := Nat.floor_le (mul_nonneg h₀ (sq_nonneg (((j+1:ℕ):ℝ))))
    change _ < (quota p j:ℝ) + 1 at ql
    change ((quota p (j+1):ℕ):ℝ) ≤ _ at qu
    push_cast at qu
    have qp' : (quota p j:ℝ) ≤ prefixCount p n := by exact_mod_cast qp
    have qr' : (prefixCount p n:ℝ) ≤ quota p (j+1) := by exact_mod_cast qr
    have low := mul_le_mul_of_nonneg_left hn' h₀
    have high := mul_le_mul_of_nonneg_left hn''.le h₀
    have d := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2*(j:ℝ)+1)
    have hd : |(prefixCount p n:ℝ)-p*(n:ℝ)| ≤ 2*(j:ℝ)+2 := by
      rw [abs_le]
      constructor <;> nlinarith
    change _ ≤ 4/(j:ℝ)
    rw [div_sub' np.ne', mul_comm (n:ℝ) p, abs_div, abs_of_pos np]
    refine (div_le_div_of_nonneg_right hd np.le).trans ?_
    apply (div_le_div_iff₀ np (by linarith : 0 < (j:ℝ))).mpr
    nlinarith
  have lim : Tendsto (fun n : ℕ => 4/(n.sqrt:ℝ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.comp sqrt_cofinal
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) bound lim)

end
end ABG4
