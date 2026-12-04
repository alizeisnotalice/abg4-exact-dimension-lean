module

public import ABG4.Calibration
public import Mathlib.Tactic

@[expose] public section

namespace ABG4
open Filter
open scoped Topology

/-- Normalized running sums of the true age charges. Both charges are
controlled by the very same signed decrement. The last hypothesis expresses
the lower entropy-to-dimension transfer by its eventual lower bounds. -/
theorem age_transfer {A G E pre : ℕ → ℝ} {e Cg Ca failure tail rate : ℝ}
    (he : 0 < e) (hg : 0 ≤ Cg) (ha : 0 ≤ Ca) (hc : 0 < Cg+Ca)
    (hpre : Tendsto pre atTop (𝓝 1))
    (hbudget : ∀ᶠ n in atTop, 1 ≤ Cg*G n + Ca*A n + failure*pre n + tail)
    (hG : ∀ᶠ n in atTop, e*G n ≤ E n)
    (hA : ∀ᶠ n in atTop, e*A n ≤ E n)
    (physical : ∀ x : ℝ, (∀ᶠ n in atTop, x ≤ E n) → x ≤ rate) :
    (1-failure-tail)*e/(Cg+Ca) ≤ rate := by
  have L : Tendsto (fun n => (1-failure*pre n-tail)*e/(Cg+Ca)) atTop
      (𝓝 ((1-failure-tail)*e/(Cg+Ca))) := by
    have H := ((((tendsto_const_nhds (x := (1:ℝ))).sub (hpre.const_mul failure)).sub_const tail).mul_const e).div_const (Cg+Ca)
    simpa using H
  by_contra! hf
  obtain ⟨x, hxr, hx⟩ := exists_between hf
  apply hxr.not_ge
  apply physical
  filter_upwards [(L.eventually_const_lt hx), hbudget, hG, hA] with n h hB h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ hg
  have h₄ := mul_le_mul_of_nonneg_left h₂ ha
  have h₅ := mul_le_mul_of_nonneg_left hB he.le
  apply h.le.trans
  apply (div_le_iff₀ hc).2
  linarith [show Cg * (e*G n) = e*(Cg*G n) by ring,
    show Ca * (e*A n) = e*(Ca*A n) by ring,
    show E n*(Cg+Ca) = Cg*E n+Ca*E n by ring]

end ABG4
