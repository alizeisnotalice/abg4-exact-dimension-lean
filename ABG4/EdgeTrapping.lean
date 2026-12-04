module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section
namespace ABG4
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- The conditional power bound at relative edge width exp(-sqrt n) is summable. -/
theorem summable_edge_profile {β : ℝ} (hb : 0 < β) :
    Summable (fun n : ℕ => Real.exp (-(β*√(n:ℝ)))) := by
  apply (summable_nat_add_iff 1).mp
  have hbase := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (24/β^4)
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ ((summable_nat_add_iff 1).mpr hbase)
  intro n
  let x : ℝ := (n+1:ℕ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hb4 : 0 < β^4 := by positivity
  have E := Real.pow_div_factorial_le_exp (β*√x) (mul_nonneg hb.le (Real.sqrt_nonneg x)) 4
  have h4 : (√x)^4 = x^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hx.le]
  norm_num [mul_pow, h4] at E
  change Real.exp (-(β*√x)) ≤ (24/β^4)*(1/x^2)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  field_simp
  nlinarith only [E]

/-- Almost-sure trapping follows from a scaled edge-strip power estimate.
Neither independence nor a Markov property is required for the bad events. -/
theorem ae_trap_of_edge_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (bad : ℕ → Set X) {C β : ℝ} (hC : 0 ≤ C) (hb : 0 < β)
    (charge : ∀ n, μ (bad n) ≤ ENNReal.ofReal (C*Real.exp (-(β*√(n:ℝ)))))
    (good : ℕ → X → Prop) (outside : ∀ n z, z ∉ bad n → good n z) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, good n z := by
  have hs := (summable_edge_profile hb).mul_left C
  have finite : (∑' n, μ (bad n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum charge)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hC (Real.exp_pos _).le) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem finite] with z hz
  exact hz.mono fun n hn => outside n z hn

/-- The log-radius loss sqrt(n) is negligible relative to the generation. -/
theorem sqrt_clock_loss : Tendsto (fun n : ℕ => √(n:ℝ)/n) atTop (𝓝 0) := by
  have h := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      (a := (1:ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hpos
  change 1/√(n:ℝ) = √(n:ℝ)/n
  field_simp [hs.ne', hpos.ne']
  simp [pow_two]

end ABG4
