module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ABG4.Certificate

@[expose] public section

namespace ABG4
open Filter
open scoped Topology

def endpoint : ℝ := 2 + (Certificate.gain : ℝ)

theorem two_lt_endpoint : 2 < endpoint := by
  have h := Certificate.calibrated_gain.2.1
  have h' : (0:ℝ) < (Certificate.gain : ℝ) := by exact_mod_cast h
  exact lt_add_of_pos_right _ h'

theorem log_eight_upper : Real.log 8 < 2079442/1000000 := by
  have he : (8:ℝ) = 2^3 := by norm_num
  rw [he, Real.log_pow]
  linarith [Real.log_two_lt_d9]

/-- Strict inequalities stay strict when the physical homogeneous lower bound is
transported from the quoted loss, decrement, age, and clock envelopes. -/
theorem homogeneous_surplus {r e t l h χ : ℝ}
    (hr : 32766/32767 < r) (he : 3549/1000000-(4/1000000)/(9/50) ≤ e)
    (ht : 0 < t) (ht' : t ≤ 74664/1000) (hl : 0 < l) (hl' : l ≤ 2079442/1000000)
    (hχ : 0 < χ) (hbridge : r*e/(t*l) ≤ h/χ-2) : endpoint*χ < h := by
  have ep : 0 < e := by linarith
  have hc : (21667200125:ℝ)/953884995657993 > 0 := by norm_num
  have eq : ((21667200125:ℝ)/953884995657993)*(74664/1000)*(2079442/1000000) =
      (32766/32767)*(3549/1000000-(4/1000000)/(9/50)) := by norm_num
  have A := mul_lt_mul_of_pos_right hr ep
  have B := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 32766/32767)
  have C := mul_le_mul ht' hl' hl.le (by norm_num : (0:ℝ) ≤ 74664/1000)
  have D := mul_le_mul_of_nonneg_left C hc.le
  have E : (21667200125:ℝ)/953884995657993 < r*e/(t*l) :=
    (lt_div_iff₀ (mul_pos ht hl)).2 (by linarith [eq, mul_assoc ((21667200125:ℝ)/953884995657993) (74664/1000) (2079442/1000000)])
  have F := E.trans_le hbridge
  have G : (2+(21667200125:ℝ)/953884995657993) < h/χ := by linarith
  have rat : (Certificate.gain : ℝ) = (21667200125:ℝ)/953884995657993 := by
    norm_num [Certificate.gain]
  simpa [endpoint, rat] using (lt_div_iff₀ hχ).mp G

noncomputable def density (s h₀ χ₀ h₁ χ₁ : ℝ) : ℝ :=
  (s*χ₀-h₀)/((s*χ₀-h₀)+(h₁-s*χ₁))

def mix (p x y : ℝ) : ℝ := (1-p)*x + p*y

theorem calibration {s h₀ χ₀ h₁ χ₁ : ℝ}
    (h₀' : h₀ ≤ s*χ₀) (h₁' : s*χ₁ < h₁) (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) :
    let p := density s h₀ χ₀ h₁ χ₁
    0 ≤ p ∧ p < 1 ∧ 0 < mix p χ₀ χ₁ ∧ mix p h₀ h₁ / mix p χ₀ χ₁ = s := by
  dsimp only
  let A := s*χ₀-h₀
  let B := h₁-s*χ₁
  have a : 0 ≤ A := sub_nonneg.mpr h₀'
  have b : 0 < B := sub_pos.mpr h₁'
  have den : 0 < A+B := add_pos_of_nonneg_of_pos a b
  change 0 ≤ A/(A+B) ∧ A/(A+B) < 1 ∧ _ ∧ _
  have np := div_nonneg a den.le
  have pp : A/(A+B) < 1 := (div_lt_one den).2 (by linarith)
  have pos : 0 < mix (A/(A+B)) χ₀ χ₁ := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr pp) c₀) (mul_nonneg np c₁.le)
  refine ⟨np, pp, pos, (div_eq_iff pos.ne').2 ?_⟩
  change (1-A/(A+B))*h₀+A/(A+B)*h₁ = s*((1-A/(A+B))*χ₀+A/(A+B)*χ₁)
  field_simp [den.ne']
  dsimp [A, B]
  ring

/-- Prefix information and contraction normalized by the generation, including
the two deviations from the frequency-weighted predictions. -/
theorem calibrated_rate {f I C : ℕ → ℝ} {p h₀ h₁ χ₀ χ₁ : ℝ}
    (freq : Tendsto f atTop (𝓝 p))
    (hI : Tendsto (fun n => I n - mix (f n) h₀ h₁) atTop (𝓝 0))
    (hC : Tendsto (fun n => C n - mix (f n) χ₀ χ₁) atTop (𝓝 0))
    (hχ : mix p χ₀ χ₁ ≠ 0) :
    Tendsto (fun n => I n/C n) atTop (𝓝 (mix p h₀ h₁ / mix p χ₀ χ₁)) := by
  have H (x y : ℝ) : Tendsto (fun n => mix (f n) x y) atTop (𝓝 (mix p x y)) :=
    (((tendsto_const_nhds.sub freq).mul_const x).add (freq.mul_const y))
  apply Tendsto.div _ _ hχ
  · simpa only [sub_add_cancel, zero_add] using hI.add (H h₀ h₁)
  · simpa only [sub_add_cancel, zero_add] using hC.add (H χ₀ χ₁)
end ABG4
