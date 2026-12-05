module

public import ABG4.RellichWedgeVolumeChart
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Fixed longitudinal weights in physical tubes
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- Each translated endpoint weight with exponent above `-1` is
integrable on a bounded longitudinal interval. -/
theorem integrableOn_abs_sub_rpow_Icc {s a b c : ℝ} (hs : -1 < s) :
    IntegrableOn (fun t : ℝ ↦ |t-c|^s) (Icc a b) := by
  let l := min a c
  let r := max b c
  have hl : l ≤ c := min_le_right a c
  have hr : c ≤ r := le_max_right b c
  have hI₁ : IntervalIntegrable (fun t : ℝ ↦ |t-c|^s) volume l c := by
    have hh := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c-l) hs)
      |>.comp_sub_left c
    rw [sub_zero, sub_sub_cancel] at hh
    apply hh.symm.congr_uIoo
    intro t ht
    rw [uIoo_of_le hl] at ht
    simp only [abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub]
  have hI₂ : IntervalIntegrable (fun t : ℝ ↦ |t-c|^s) volume c r := by
    have hh := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r-c) hs)
      |>.comp_sub_right c
    rw [zero_add, sub_add_cancel] at hh
    apply hh.congr_uIoo
    intro t ht
    rw [uIoo_of_le hr] at ht
    simp only [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (hl.trans hr)).mp (hI₁.trans hI₂)
  exact hi.mono_set fun _ ht ↦ ⟨(min_le_left _ _).trans ht.1,ht.2.trans (le_max_left _ _)⟩

/-- Finite collections of endpoint powers may serve as a single fixed
integrable longitudinal weight, even with the R42 exponents. -/
theorem integrableOn_r42_endpoint_weight {ι : Type*} [Fintype ι] (c : ι → ℝ) (a b : ℝ) :
    IntegrableOn (fun t ↦ 1 + ∑ i, |t - c i|^(-19/20 : ℝ)) (Icc a b) := by
  have h₁ : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  exact h₁.add (integrable_finsetSum _ fun i _ ↦ integrableOn_abs_sub_rpow_Icc (by norm_num))

/-- The tube cross section contributes a factor `ρ²`. A fixed integrable
longitudinal weight and a transverse square bound of order `ρ^γ` with
`γ > 1` give a squared-value integral little-o of `ρ³`. -/
theorem tendsto_weighted_tube_leakage {A a b γ : ℝ} (hA : 0 ≤ A) (hγ : 1 < γ)
    (f : ℝ → ℂ × ℝ → ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hF : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      IntegrableOn (f ρ) (closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b))
    (hPos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᵐ w ∂volume.restrict
      (closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b), 0 ≤ f ρ w)
    (hBd : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᵐ w ∂volume.restrict
      (closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b), f ρ w ≤ ρ^γ * g w.2) :
    Tendsto (fun ρ ↦ (∫ w in closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b, f ρ w) / ρ^3)
      (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hpow : Tendsto (fun ρ : ℝ ↦ ρ^(γ-1)) (𝓝[>] 0) (𝓝 0) := by
    have hpp : 0 < γ-1 := by linarith
    simpa only [ContinuousWithinAt, Real.zero_rpow hpp.ne'] using
      (Real.continuousAt_rpow_const 0 _ (Or.inr hpp.le)).continuousWithinAt (s := Ioi 0)
  have hDom : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      (∫ w in closedBall (0 : ℂ) (A*ρ) ×ˢ Icc a b, f ρ w) / ρ^3 ≤
        (Real.pi * A^2 * ∫ t in Icc a b, g t) * ρ^(γ-1) := by
    filter_upwards [hp,hF,hBd] with ρ hρ hi hb
    let D := closedBall (0 : ℂ) (A*ρ)
    let T := Icc a b
    let G := fun t ↦ ρ^γ * g t
    have hDi : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) D :=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hTi : IntegrableOn G T := hg.const_mul _
    have hProdI : IntegrableOn (fun w : ℂ × ℝ ↦ G w.2) (D ×ˢ T) := by
      change Integrable (fun w : ℂ × ℝ ↦ G w.2) (volume.restrict (D ×ˢ T))
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [one_mul] using hDi.mul_prod hTi
    have hCmp := integral_mono_ae hi hProdI hb
    have hProd : (∫ w in D ×ˢ T, G w.2) = volume.real D * (∫ t in T, G t) := by
      rw [Measure.volume_eq_prod]
      simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using
        (setIntegral_prod_mul (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℝ))
          (fun _ : ℂ ↦ (1 : ℝ)) G D T)
    have hVol : (volume : Measure ℂ).real D = Real.pi * (A*ρ)^2 := by
      rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (mul_nonneg hA hρ.le)]
      simp [mul_comm]
    have he : ρ^γ = ρ^(γ-1) * ρ := by
      calc
        _ = ρ ^ ((γ-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hρ, Real.rpow_one]
    rw [hProd,hVol,show G = fun t ↦ ρ^γ * g t from rfl,integral_const_mul,he] at hCmp
    refine (div_le_div_of_nonneg_right hCmp (by positivity)).trans_eq ?_
    dsimp [T]
    field_simp
  refine squeeze_zero' ?_ hDom (by
    simpa only [mul_zero] using hpow.const_mul (Real.pi*A^2*∫ t in Icc a b, g t))
  filter_upwards [hp,hPos] with ρ hρ h0
  exact div_nonneg (integral_nonneg_of_ae h0) (by positivity)

#print axioms integrableOn_abs_sub_rpow_Icc
#print axioms integrableOn_r42_endpoint_weight
#print axioms tendsto_weighted_tube_leakage

end
end ABG4.Rellich
