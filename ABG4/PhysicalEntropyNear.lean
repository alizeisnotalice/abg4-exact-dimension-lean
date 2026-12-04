module

public import ABG4.Certificate
public import ABG4.SurfaceEntropy
public import Harmonic.PlanarBalance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Physical site entropy near the replacement

These estimates take the physical trace, Jacobian and period-averaging
bounds as inputs. The far shared-boundary moment is a separate input to
the final combination.
-/

@[expose] public section

namespace ABG4.PhysicalEntropyNear
open Set MeasureTheory Filter Harmonic
open scoped ENNReal

theorem fluxEntropy_tangent_remainder {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ fluxEntropy x - fluxEntropy y - (1 + Real.log y) * (x - y) ∧
    fluxEntropy x - fluxEntropy y - (1 + Real.log y) * (x - y) ≤ (x - y)^2 / y := by
  rcases hx.eq_or_lt with h | hx
  · subst x
    simp only [fluxEntropy, zero_mul, zero_sub, neg_sq]
    rw [show y^2/y = y by field_simp]
    constructor <;> linarith only [hy]
  have lo := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hi := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne'] at lo
  rw [Real.log_div hx.ne' hy.ne'] at hi
  have hlo := mul_le_mul_of_nonneg_right lo hx.le
  have hhi := mul_le_mul_of_nonneg_right hi hx.le
  simp only [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at hlo
  unfold fluxEntropy
  constructor
  · linarith only [hlo]
  · calc
      _ = (Real.log x - Real.log y) * x - (x - y) := by ring
      _ ≤ (x / y - 1) * x - (x - y) := sub_le_sub_right hhi _
      _ = _ := by field_simp

private theorem log_two_le_three_quarters : Real.log 2 ≤ (3/4:ℝ) :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem core_log_bounds {y : ℝ} (hy₀ : (1/128:ℝ) ≤ y) (hy₁ : y ≤ 2048) :
    |1 + Real.log y| ≤ 10 ∧ |fluxEntropy y| ≤ 2^15 := by
  have hy : 0 < y := (by norm_num : (0:ℝ) < 1/128).trans_le hy₀
  have hlo := Real.log_le_log (by norm_num : (0:ℝ) < 1/128) hy₀
  have hhi := Real.log_le_log hy hy₁
  rw [show (1/128:ℝ) = ((2:ℝ)^7)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at hlo
  rw [show (2048:ℝ) = (2:ℝ)^11 by norm_num, Real.log_pow] at hhi
  norm_num at hlo hhi
  have hL : |Real.log y| ≤ 9 := abs_le.mpr
    ⟨by linarith [log_two_le_three_quarters], by linarith [log_two_le_three_quarters]⟩
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_one]
    linarith
  · rw [fluxEntropy, abs_mul, abs_of_pos hy]
    exact (mul_le_mul hy₁ hL (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Pointwise core error in projected coordinates. The last term is the
change in the surface Jacobian, applied to the model flux. -/
theorem core_entropy_pointwise {x y j j₀ J : ℝ}
    (hx : 0 ≤ x) (hy₀ : (1/128:ℝ) ≤ y) (hy₁ : y ≤ 2048)
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ 2) (hJ : |j - j₀| ≤ J) :
    |j * fluxEntropy x - j₀ * fluxEntropy y| ≤
      2 * (10 * |x - y| + 128 * (x - y)^2) + 2^15 * J := by
  have hy : 0 < y := (by norm_num : (0:ℝ) < 1/128).trans_le hy₀
  obtain ⟨hlo, hhi⟩ := fluxEntropy_tangent_remainder hx hy
  obtain ⟨hLog, hEnt⟩ := core_log_bounds hy₀ hy₁
  let d := fluxEntropy x - fluxEntropy y - (1 + Real.log y) * (x - y)
  have hNonneg : 0 ≤ d := hlo
  have hBound : d ≤ 128 * (x-y)^2 := calc
    _ ≤ (x-y)^2 / y := hhi
    _ ≤ 128 * (x-y)^2 := by
      apply (div_le_iff₀ hy).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hy₀) (sq_nonneg (x-y))]
  have hdiff : |fluxEntropy x - fluxEntropy y| ≤ 10 * |x-y| + 128 * (x-y)^2 := calc
    _ = |(1 + Real.log y) * (x-y) + d| := by congr 1; dsimp [d]; ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hNonneg]
      exact add_le_add (mul_le_mul_of_nonneg_right hLog (abs_nonneg _)) hBound
  calc
    _ = |j * (fluxEntropy x - fluxEntropy y) + (j-j₀) * fluxEntropy y| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg hj₀, abs_mul]
      exact add_le_add (mul_le_mul hj₁ hdiff (abs_nonneg _) (by norm_num))
        (by rw [mul_comm (2^15:ℝ) J]; exact mul_le_mul hJ hEnt (abs_nonneg _) (le_trans (abs_nonneg _) hJ))

theorem core_mass_pointwise {x y j j₀ J : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 2048)
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ 2) (hJ : |j - j₀| ≤ J) :
    |j*x-j₀*y| ≤ 2*|x-y|+2048*J := by
  calc
    _ = |j*(x-y)+(j-j₀)*y| := by congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hj₀, abs_of_nonneg hy₀, mul_comm (2048:ℝ) J]
      exact add_le_add (mul_le_mul_of_nonneg_right hj₁ (abs_nonneg _))
        (mul_le_mul hJ hy₁ hy₀ ((abs_nonneg _).trans hJ))

section Integration

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}

/-- Convert the squared trace bound to an integrated absolute error on a
cap of area at most the square of its radius parameter. -/
theorem trace_L1_le {f : X → ℝ} [IsFiniteMeasure σ] (hf : Integrable f σ)
    (hf₂ : Integrable (fun x => (f x)^2) σ)
    {Q a : ℝ} (hQ : 0 < Q) (ha : 0 < a)
    (hTrace : (∫ x, (f x)^2 ∂σ) ≤ Q^2) (hArea : σ.real univ ≤ a^2) :
    (∫ x, |f x| ∂σ) ≤ Q*a := by
  have h := integral_mono_ae (hf.abs.const_mul (2*Q*a))
    ((hf₂.const_mul (a^2)).add (integrable_const (μ := σ) (Q^2)))
    (ae_of_all σ fun x => by
      change 2*Q*a*|f x| ≤ a^2*(f x)^2 + Q^2
      rw [← sq_abs (f x)]
      nlinarith only [sq_nonneg (a*|f x| - Q)])
  simp only [Pi.add_apply, integral_add, hf₂.const_mul, integrable_const,
    integral_const_mul, integral_const, smul_eq_mul] at h
  have hb := mul_le_mul_of_nonneg_left hTrace (sq_nonneg a)
  have hc := mul_le_mul_of_nonneg_right hArea (sq_nonneg Q)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2*Q*a by positivity)).mp
  exact h.trans ((add_le_add hb hc).trans_eq (by ring))

private theorem abs_integral_of_ae_bound {f g : X → ℝ}
    (hf : AEStronglyMeasurable f σ) (hg : Integrable g σ)
    (h : ∀ᵐ x ∂σ, |f x| ≤ g x) : |∫ x, f x ∂σ| ≤ ∫ x, g x ∂σ := by
  have hfInt := hg.mono' hf (by simpa only [Real.norm_eq_abs] using h)
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hfInt.abs hg h)

/-- Integrating the projected trace error and surface Jacobian error gives
the pre-period-averaging core mass and entropy errors. -/
theorem core_trace_bounds [IsFiniteMeasure σ] {q model Jactual Jmodel : X → ℝ}
    (qMeas : AEStronglyMeasurable q σ) (modelMeas : AEStronglyMeasurable model σ)
    (JaMeas : AEStronglyMeasurable Jactual σ) (JmMeas : AEStronglyMeasurable Jmodel σ)
    (h₁ : Integrable (fun x => q x - model x) σ)
    (h₂ : Integrable (fun x => (q x - model x)^2) σ)
    (hq : 0 ≤ᵐ[σ] q) (hModel : ∀ᵐ x ∂σ, 1/128 ≤ model x ∧ model x ≤ 2048)
    (hJa : ∀ᵐ x ∂σ, 0 ≤ Jactual x ∧ Jactual x ≤ 2)
    {Q J : ℝ} (hQ : 0 < Q) (hJ : 0 ≤ J)
    (jacobian : ∀ᵐ x ∂σ, |Jactual x - Jmodel x| ≤ J)
    (area : σ.real univ ≤ 1) (trace : (∫ x, (q x-model x)^2 ∂σ) ≤ Q^2) :
    |∫ x, Jactual x*q x - Jmodel x*model x ∂σ| ≤ 2*Q+2048*J ∧
    |∫ x, Jactual x*fluxEntropy (q x) - Jmodel x*fluxEntropy (model x) ∂σ| ≤
      2*(10*Q+128*Q^2)+2^15*J := by
  have hTrace₁ := trace_L1_le h₁ h₂ hQ (show (0:ℝ) < 1 by norm_num)
    trace (by simpa using area)
  simp only [mul_one] at hTrace₁
  constructor
  · have hE := abs_integral_of_ae_bound
      ((JaMeas.mul qMeas).sub (JmMeas.mul modelMeas))
      ((h₁.abs.const_mul 2).add (integrable_const (μ := σ) (2048*J))) (by
        filter_upwards [hModel, hJa, jacobian] with x hm hj hJx
        exact core_mass_pointwise ((by norm_num : (0:ℝ) ≤ 1/128).trans hm.1) hm.2 hj.1 hj.2 hJx)
    change |∫ x, Jactual x*q x - Jmodel x*model x ∂σ| ≤ _ at hE
    simp only [Pi.add_apply, integral_add (h₁.abs.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul] at hE
    have hJarea : σ.real univ * (2048*J) ≤ 1 * (2048*J) :=
      mul_le_mul_of_nonneg_right area (by positivity)
    nlinarith only [hE, hTrace₁, hJarea]
  · have hqLog := (Real.measurable_log.comp_aemeasurable qMeas.aemeasurable).aestronglyMeasurable
    have hmLog := (Real.measurable_log.comp_aemeasurable modelMeas.aemeasurable).aestronglyMeasurable
    have hQe := (h₁.abs.const_mul 10).add (h₂.const_mul 128)
    have hE := abs_integral_of_ae_bound
      ((JaMeas.mul (qMeas.mul hqLog)).sub (JmMeas.mul (modelMeas.mul hmLog)))
      ((hQe.const_mul 2).add (integrable_const (μ := σ) (2^15*J))) (by
        filter_upwards [hq, hModel, hJa, jacobian] with x hx hm hj hJx
        exact core_entropy_pointwise hx hm.1 hm.2 hj.1 hj.2 hJx)
    change |∫ x, Jactual x*fluxEntropy (q x) - Jmodel x*fluxEntropy (model x) ∂σ| ≤
      ∫ x, 2*(10*|q x-model x|+128*(q x-model x)^2)+2^15*J ∂σ at hE
    have hA : Integrable (fun x => 2*(10*|q x-model x|+128*(q x-model x)^2)) σ := hQe.const_mul 2
    have hB : Integrable (fun x => 10*|q x-model x|) σ := h₁.abs.const_mul 10
    have hC : Integrable (fun x => 128*(q x-model x)^2) σ := h₂.const_mul 128
    rw [integral_add hA (integrable_const (μ := σ) (2^15*J)), integral_const_mul,
      integral_add hB hC] at hE
    simp only [integral_const_mul, integral_const, smul_eq_mul] at hE
    have hJarea : σ.real univ * (2^15*J) ≤ 1 * (2^15*J) :=
      mul_le_mul_of_nonneg_right area (by positivity)
    nlinarith only [hE, hTrace₁, trace, hJarea]

/-- The same projected trace estimate on the much smaller rim controls
its true flux mass, using its actual graph Jacobian. -/
theorem new_rim_mass [IsFiniteMeasure σ] {q model jac : X → ℝ}
    (hFlux : Integrable (fun x => jac x*q x) σ)
    (h₁ : Integrable (fun x => q x-model x) σ)
    (h₂ : Integrable (fun x => (q x-model x)^2) σ)
    (hJac : ∀ᵐ x ∂σ, 0 ≤ jac x ∧ jac x ≤ 2)
    (hModel : ∀ᵐ x ∂σ, model x ≤ 2048)
    {Q a : ℝ} (hQ : 0 < Q) (ha : 0 < a)
    (hArea : σ.real univ ≤ a^2) (hTrace : (∫ x, (q x-model x)^2 ∂σ) ≤ Q^2) :
    (∫ x, jac x*q x ∂σ) ≤ 4096*a^2+2*Q*a := by
  have h := integral_mono_ae hFlux ((integrable_const (μ := σ) (4096:ℝ)).add (h₁.abs.const_mul 2)) (by
    filter_upwards [hJac, hModel] with x hj hm
    have hq : q x ≤ 2048 + |q x-model x| := by linarith [le_abs_self (q x-model x)]
    change jac x*q x ≤ 4096+2*|q x-model x|
    calc
      _ ≤ jac x * (2048 + |q x-model x|) := mul_le_mul_of_nonneg_left hq hj.1
      _ ≤ 2 * (2048 + |q x-model x|) := mul_le_mul_of_nonneg_right hj.2 (by positivity)
      _ = _ := by ring)
  simp only [Pi.add_apply, integral_add (integrable_const (μ := σ) (4096:ℝ)) (h₁.abs.const_mul 2),
    integral_const_mul, integral_const, smul_eq_mul] at h
  have h₁bound := trace_L1_le h₁ h₂ hQ ha hTrace hArea
  linarith only [h, h₁bound, hArea]

end Integration

section Jensen

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}

private theorem weighted_log_integrable {h q : X → ℝ}
    (hh : Integrable h σ) (hq : Integrable q σ)
    (hq₂ : Integrable (fun x => (q x)^2) σ)
    (h0 : 0 ≤ᵐ[σ] h) (hLE : h ≤ᵐ[σ] q) :
    Integrable (fun x => h x * Real.log (1+q x)) σ := by
  have hLog : AEMeasurable (fun x => Real.log (1+q x)) σ :=
    Real.measurable_log.comp_aemeasurable ((aemeasurable_const (b := (1:ℝ))).add hq.aemeasurable)
  apply hq₂.mono' (hh.aestronglyMeasurable.mul hLog.aestronglyMeasurable)
  filter_upwards [h0, hLE] with x h0 hLE
  have hq₀ : 0 ≤ q x := h0.trans hLE
  have hlog₀ := Real.log_nonneg (by linarith : 1 ≤ 1 + q x)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + q x by linarith)
  change ‖h x*Real.log (1+q x)‖ ≤ q x^2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hlog₀)]
  exact (mul_le_mul hLE (by linarith : Real.log (1+q x) ≤ q x) hlog₀ hq₀).trans_eq (sq _).symm

/-- The weighted logarithm estimate follows by integrating the upper
tangent at `1+C/M`. Taking a mass bound `M` directly also covers zero
actual increment mass. -/
theorem weighted_log_cap {h q : X → ℝ} (hh : Integrable h σ) (hq : Integrable q σ)
    (hq₂ : Integrable (fun x => (q x)^2) σ) (h0 : 0 ≤ᵐ[σ] h) (hLE : h ≤ᵐ[σ] q)
    {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (mass : (∫ x, h x ∂σ) ≤ M) (moment : (∫ x, (q x)^2 ∂σ) ≤ C) :
    (∫ x, h x*Real.log (1+q x) ∂σ) ≤ M*Real.log (1+C/M) := by
  let B := 1+C/M
  have hB : 1 ≤ B := by dsimp [B]; linarith [div_nonneg hC hM.le]
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let c := Real.log B + B⁻¹ - 1
  have hc : 0 ≤ c := by
    dsimp [c]
    have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hBpos)
    rw [Real.log_inv] at ht
    linarith
  have he := integral_mono_ae (weighted_log_integrable hh hq hq₂ h0 hLE)
    ((hh.const_mul c).add (hq₂.const_mul B⁻¹)) (by
      filter_upwards [h0, hLE] with x h0 hLE
      change 0 ≤ h x at h0
      have hq₀ := h0.trans hLE
      have hqpos : 0 < 1 + q x := by linarith
      have ht := Real.log_le_sub_one_of_pos (div_pos hqpos hBpos)
      rw [Real.log_div hqpos.ne' hBpos.ne'] at ht
      change h x * Real.log (1 + q x) ≤ c * h x + B⁻¹ * q x ^ 2
      calc
        _ ≤ h x * (Real.log B + (1+q x)/B - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
        _ = c*h x+B⁻¹*(h x*q x) := by dsimp [c]; rw [div_eq_mul_inv]; ring
        _ ≤ _ := add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (show h x * q x ≤ q x ^ 2 from (mul_le_mul_of_nonneg_right hLE hq₀).trans_eq (sq _).symm)
            (inv_nonneg.mpr hBpos.le)))
  calc
    _ ≤ c*(∫ x, h x ∂σ) + B⁻¹*(∫ x, (q x)^2 ∂σ) := by
      simpa only [Pi.add_apply, integral_add (hh.const_mul c) (hq₂.const_mul B⁻¹),
        integral_const_mul] using he
    _ ≤ c*M + B⁻¹*C :=
      add_le_add (mul_le_mul_of_nonneg_left mass hc) (mul_le_mul_of_nonneg_left moment (inv_nonneg.mpr hBpos.le))
    _ = M * Real.log (1+C/M) := by
      have hBM : B*M = M+C := by dsimp [B]; field_simp
      have hEq : B⁻¹*(M+C) = M := by rw [← hBM, ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
      change (Real.log B+B⁻¹-1)*M+B⁻¹*C = M*Real.log B
      linarith only [show B⁻¹*(M+C) = M from hEq]

private theorem log_bound_of_mass {M : ℝ} {k : ℕ}
    (hM : 0 < M) (hPow : 1 + (2:ℝ)^48/M ≤ (2:ℝ)^k) :
    Real.log (1 + (2:ℝ)^48/M) ≤ k * (3/4:ℝ) := by
  have hC : 0 ≤ (2:ℝ)^48/M := by positivity
  calc
    _ ≤ Real.log ((2:ℝ)^k) := Real.log_le_log (by linarith) hPow
    _ = k * Real.log 2 := Real.log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left log_two_le_three_quarters (Nat.cast_nonneg _)

private theorem log_rim_cap {M : ℝ} (hM : (1:ℝ)/(2:ℝ)^46 ≤ M) :
    Real.log (1 + (2:ℝ)^48/M) ≤ 90 := by
  have Mpos : 0 < M := (by positivity : (0:ℝ) < 1/(2:ℝ)^46).trans_le hM
  have hPow : 1 + (2:ℝ)^48/M ≤ (2:ℝ)^95 := by
    have := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ)^48 by positivity)
      (show (0:ℝ) < 1/(2:ℝ)^46 by positivity) hM
    norm_num at this ⊢
    linarith
  exact (log_bound_of_mass Mpos hPow).trans (by norm_num)

private theorem log_near_cap {M : ℝ} (hM : (1:ℝ)/(2:ℝ)^27 ≤ M) :
    Real.log (1 + (2:ℝ)^48/M) ≤ 76 := by
  have Mpos : 0 < M := (by positivity : (0:ℝ) < 1/(2:ℝ)^27).trans_le hM
  have hPow : 1 + (2:ℝ)^48/M ≤ (2:ℝ)^76 := by
    have := div_le_div_of_nonneg_left (show 0 ≤ (2:ℝ)^48 by positivity)
      (show (0:ℝ) < 1/(2:ℝ)^27 by positivity) hM
    norm_num at this ⊢
    linarith
  exact (log_bound_of_mass Mpos hPow).trans (by norm_num)

private theorem abs_fluxEntropy_le {q : ℝ} (hq : 0 ≤ q) :
    |fluxEntropy q| ≤ 1 + q * Real.log (1+q) := by
  have hlog : 0 ≤ Real.log (1+q) := Real.log_nonneg (by linarith)
  rcases hq.eq_or_lt with h | hq
  · simp [← h, fluxEntropy]
  by_cases hq₁ : q ≤ 1
  · calc
      _ ≤ 1 := by rw [fluxEntropy, mul_comm]; exact (Real.abs_log_mul_self_lt q hq hq₁).le
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hq.le hlog)
  · have hq' : 1 ≤ q := le_of_lt (not_le.mp hq₁)
    have hlog' := Real.log_nonneg hq'
    rw [fluxEntropy, abs_of_nonneg (mul_nonneg hq.le hlog')]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hq (by linarith)) hq.le).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Absolute entropy on one rim using its area, flux mass and square
moment. The factor 90 is the certified scalar logarithm bound. -/
theorem rim_entropy_bound [IsFiniteMeasure σ] {q : X → ℝ}
    (hq : Integrable q σ) (hq₂ : Integrable (fun x => (q x)^2) σ) (h0 : 0 ≤ᵐ[σ] q)
    {A M : ℝ} (hM : (1:ℝ)/(2:ℝ)^46 ≤ M) (area : σ.real univ ≤ A)
    (mass : (∫ x, q x ∂σ) ≤ M) (moment : (∫ x, (q x)^2 ∂σ) ≤ (2:ℝ)^48) :
    |∫ x, fluxEntropy (q x) ∂σ| ≤ A + 90*M := by
  have hInt := weighted_log_integrable hq hq hq₂ h0 (Filter.Eventually.of_forall fun _ => le_rfl)
  have hDom := (integrable_const (μ := σ) (1:ℝ)).add hInt
  have hLog := (Real.measurable_log.comp_aemeasurable hq.aemeasurable).aestronglyMeasurable
  have hf := hDom.mono' (f := fun x => fluxEntropy (q x)) (hq.aestronglyMeasurable.mul hLog)
    (h0.mono fun _ hx => by
    rw [Real.norm_eq_abs]
    exact abs_fluxEntropy_le hx)
  have h := integral_mono_ae hf.abs hDom (h0.mono fun _ hx => abs_fluxEntropy_le hx)
  have Mpos : 0 < M := (by positivity : (0:ℝ) < 1/(2:ℝ)^46).trans_le hM
  have hLog := weighted_log_cap hq hq hq₂ h0 (Filter.Eventually.of_forall fun _ => le_rfl)
    Mpos (by positivity : 0 ≤ (2:ℝ)^48) mass moment
  calc
    _ ≤ _ := abs_integral_le_integral_abs
    _ ≤ σ.real univ + (∫ x, q x*Real.log (1+q x) ∂σ) := by
      simpa only [Pi.add_apply, integral_add (integrable_const (μ := σ) (1:ℝ)) hInt,
        integral_const, smul_eq_mul, mul_one] using h
    _ ≤ _ := add_le_add area (hLog.trans (by
      rw [mul_comm 90 M]
      exact mul_le_mul_of_nonneg_left (log_rim_cap hM) Mpos.le))

private theorem shared_pointwise {old new : ℝ} (hOld : 0 ≤ old) (hNew : old ≤ new) :
    fluxEntropy new - fluxEntropy old ≤ (new-old) + (new-old)*Real.log (1+new) := by
  rcases (hOld.trans hNew).eq_or_lt with h | h
  · have e : old = 0 := le_antisymm (h ▸ hNew) hOld
    simp [e, ← h, fluxEntropy]
  have hh := (fluxEntropy_tangent_remainder hOld h).1
  calc
    _ ≤ (new-old) + (new-old)*Real.log new := by nlinarith
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (Real.log_le_log h (show new ≤ 1 + new by linarith)) (sub_nonneg.mpr hNew))

/-- The shared-near entropy increase in normalized flux units. The
incoming bound may be zero, and the logarithmic estimate still applies. -/
theorem shared_near_entropy_bound {old new : X → ℝ}
    (hold : Integrable old σ) (hnew : Integrable new σ)
    (hnew₂ : Integrable (fun x => (new x)^2) σ)
    (hEntropy : Integrable (fun x => fluxEntropy (new x) - fluxEntropy (old x)) σ)
    (h0 : 0 ≤ᵐ[σ] old) (hLE : old ≤ᵐ[σ] new)
    {massCap : ℝ} (mass : (∫ x, new x-old x ∂σ) ≤ massCap)
    (moment : (∫ x, (new x)^2 ∂σ) ≤ (2:ℝ)^48) :
    (∫ x, fluxEntropy (new x) - fluxEntropy (old x) ∂σ) ≤
      77 * max ((1:ℝ)/(2:ℝ)^27) massCap := by
  let h := fun x => new x - old x
  let M := max ((1:ℝ)/(2:ℝ)^27) massCap
  have hM : (1:ℝ)/(2:ℝ)^27 ≤ M := le_max_left _ _
  have Mpos : 0 < M := (by positivity : (0:ℝ) < 1/(2:ℝ)^27).trans_le hM
  have hh : Integrable h σ := hnew.sub hold
  have hNonneg : 0 ≤ᵐ[σ] h := hLE.mono fun _ hx => sub_nonneg.mpr hx
  have hhLE : h ≤ᵐ[σ] new := h0.mono fun _ hx => sub_le_self _ hx
  have hInt := weighted_log_integrable hh hnew hnew₂ hNonneg hhLE
  have hmono := integral_mono_ae hEntropy (hh.add hInt) (by
    filter_upwards [h0, hLE] with x h0 hLE
    exact shared_pointwise h0 hLE)
  have hMass : (∫ x, h x ∂σ) ≤ M := mass.trans (le_max_right _ _)
  have hlog := weighted_log_cap hh hnew hnew₂ hNonneg hhLE Mpos
    (by positivity : 0 ≤ (2:ℝ)^48) hMass moment
  simp only [Pi.add_apply, integral_add hh hInt] at hmono
  have hProd : M*Real.log (1+(2:ℝ)^48/M) ≤ M*76 :=
    mul_le_mul_of_nonneg_left (log_near_cap hM) Mpos.le
  change _ ≤ 77*M
  linarith only [hmono, hMass, hlog, hProd]

end Jensen

section BrownianBalance

private theorem real_density_apply {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {q : X → ℝ} (hq : Integrable q σ) (h0 : 0 ≤ᵐ[σ] q)
    {s : Set X} (hS : MeasurableSet s) :
    (σ.withDensity (fun x => ENNReal.ofReal (q x))).real s = ∫ x in s, q x ∂σ := by
  rw [withDensity_real_apply_eq_integral (hq.aemeasurable.restrict.ennreal_ofReal)
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hS.nullMeasurableSet]
  apply integral_congr_ae
  exact (ae_restrict_of_ae h0).mono fun _ hx => ENNReal.toReal_ofReal hx

/-- Nested continuation supplies both the monotone shared flux and its
normalized mass bound for the true planar entrance measures. The two
surface density identities describe the same near part of the shared
boundary before and after the replacement. -/
theorem shared_near_of_planar_balance {n : ℕ} {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hOutward : upperHalfSpace n ⊆ D) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : MeasurableSet Q) (hFin : volume Q < ∞)
    (hOut : ∀ x ∉ Q, planeEmbed x ∉ U)
    {near : Set (Ambient (n+1))} (hNear : MeasurableSet near)
    (hShared : near ⊆ frontier D ∩ frontier U)
    {σ : Measure (Ambient (n+1))} {scale : ℝ} (hScale : 0 < scale)
    {old new : Ambient (n+1) → ℝ}
    (hOld : Integrable old σ) (hNew : Integrable new σ)
    (hOld0 : 0 ≤ᵐ[σ] old) (hNew0 : 0 ≤ᵐ[σ] new)
    (hOldDensity : (restrictedEntranceMeasure hD Q).restrict near =
      σ.withDensity (fun x => ENNReal.ofReal (scale * old x)))
    (hNewDensity : (restrictedEntranceMeasure hU Q).restrict near =
      σ.withDensity (fun x => ENNReal.ofReal (scale * new x)))
    {massCap : ℝ} (hPatchMass :
      (planarEntranceMeasure hD).real (frontier D \ frontier U) -
        (planarEntranceMeasure hU).real (frontier U \ frontier D) ≤ scale*massCap) :
    old ≤ᵐ[σ] new ∧ (∫ x, new x - old x ∂σ) ≤ massCap := by
  obtain ⟨gain, hGainFin, _, _, hGain, _, hBalance⟩ :=
    planarEntranceMeasure_nested_balance hD hU hOutward hSub hLower hQ hFin hOut
  let μ := restrictedEntranceMeasure hD Q
  let ν := restrictedEntranceMeasure hU Q
  let : IsFiniteMeasure μ :=
    restrictedEntranceMeasure_isFinite hD (fun z hz => hLower z (hSub hz)) hFin
  let : IsFiniteMeasure ν := restrictedEntranceMeasure_isFinite hU hLower hFin
  let : IsFiniteMeasure gain := hGainFin
  have hEq : μ.restrict near + gain.restrict near = ν.restrict near := by
    have h := congrArg (fun m : Measure (Ambient (n+1)) => m.restrict near) hGain
    rwa [Measure.restrict_add, Measure.restrict_restrict hNear,
      Measure.restrict_restrict hNear, inter_eq_left.mpr hShared] at h
  have hMassEq (s : Set (Ambient (n+1))) (hs : MeasurableSet s) :
      scale*(∫ x in s, new x ∂σ) =
        scale*(∫ x in s, old x ∂σ) + (gain.restrict near).real s := by
    have h := congrArg (fun m : Measure (Ambient (n+1)) => m.real s) hEq.symm
    rw [measureReal_add_apply] at h
    change ((restrictedEntranceMeasure hU Q).restrict near).real s =
      ((restrictedEntranceMeasure hD Q).restrict near).real s + (gain.restrict near).real s at h
    rw [hNewDensity, hOldDensity,
      real_density_apply (hNew.const_mul scale) (hNew0.mono fun _ hx => mul_nonneg hScale.le hx) hs,
      real_density_apply (hOld.const_mul scale) (hOld0.mono fun _ hx => mul_nonneg hScale.le hx) hs,
      integral_const_mul, integral_const_mul] at h
    exact h
  constructor
  · apply ae_le_of_forall_setIntegral_le hOld hNew
    intro s hs _
    apply (mul_le_mul_iff_of_pos_left hScale).mp
    rw [hMassEq s hs]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · have hMass := hMassEq univ MeasurableSet.univ
    simp only [Measure.restrict_univ, measureReal_restrict_apply_univ] at hMass
    have hNearGain : gain.real near ≤ gain.real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    rw [hBalance] at hPatchMass
    rw [integral_sub hNew hOld]
    apply (mul_le_mul_iff_of_pos_left hScale).mp
    linarith only [hMass, hNearGain, hPatchMass]

end BrownianBalance

section CertifiedSite

open ABG4.Certificate

/-- The certified new rim mass follows from the projected trace on the
actual rim. The area formula identifies its physical flux integral with
the projected integral weighted by the true surface Jacobian. -/
theorem certified_new_rim_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {projection : Measure X} [IsFiniteMeasure projection] {surface : Measure Y}
    {q model jac : X → ℝ} {qSurface : Y → ℝ}
    (hAreaFormula : (∫ x, qSurface x ∂surface) = ∫ x, jac x*q x ∂projection)
    (hFlux : Integrable (fun x => jac x*q x) projection)
    (h₁ : Integrable (fun x => q x-model x) projection)
    (h₂ : Integrable (fun x => (q x-model x)^2) projection)
    (hJac : ∀ᵐ x ∂projection, 0 ≤ jac x ∧ jac x ≤ 2)
    (hModel : ∀ᵐ x ∂projection, model x ≤ 2048)
    (hArea : projection.real univ ≤ (Certificate.rim:ℝ))
    (hTrace : (∫ x, (q x-model x)^2 ∂projection) ≤ (Certificate.Q:ℝ)^2) :
    (∫ x, qSurface x ∂surface) ≤ (Certificate.newRim:ℝ) := by
  have hRim : (Certificate.rim:ℝ) = ((1:ℝ)/(2:ℝ)^20)^2 := by
    norm_num [Certificate.rim, Certificate.w]
  have hQ : 0 < (Certificate.Q:ℝ) := by
    exact_mod_cast (show 0 < Certificate.Q by decide +kernel)
  rw [hRim] at hArea
  rw [hAreaFormula]
  apply (new_rim_mass hFlux h₁ h₂ hJac hModel hQ
    (show 0 < (1:ℝ)/(2:ℝ)^20 by positivity) hArea hTrace).trans_eq
  unfold Certificate.newRim
  push_cast
  rw [hRim]

/-- Both true surface rim integrals satisfy the stated absolute entropy
budget once their mass and square moment are bounded. -/
theorem certified_rim_entropies {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {σOld : Measure X} {σNew : Measure Y} [IsFiniteMeasure σOld] [IsFiniteMeasure σNew]
    {old : X → ℝ} {new : Y → ℝ}
    (ho : Integrable old σOld) (hn : Integrable new σNew)
    (ho₂ : Integrable (fun x => (old x)^2) σOld) (hn₂ : Integrable (fun x => (new x)^2) σNew)
    (ho0 : 0 ≤ᵐ[σOld] old) (hn0 : 0 ≤ᵐ[σNew] new)
    (hoArea : σOld.real univ ≤ (Certificate.rim:ℝ))
    (hnArea : σNew.real univ ≤ (Certificate.rim:ℝ))
    (hoMass : (∫ x, old x ∂σOld) ≤ (Certificate.oldRim:ℝ))
    (hnMass : (∫ x, new x ∂σNew) ≤ (Certificate.newRim:ℝ))
    (hoMoment : (∫ x, (old x)^2 ∂σOld) ≤ (2:ℝ)^48)
    (hnMoment : (∫ x, (new x)^2 ∂σNew) ≤ (2:ℝ)^48) :
    |∫ x, fluxEntropy (old x) ∂σOld| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
    |∫ x, fluxEntropy (new x) ∂σNew| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) := by
  have hOld : (1:ℝ)/(2:ℝ)^46 ≤ (Certificate.oldRim:ℝ) := by
    norm_num [Certificate.oldRim, Certificate.rim, Certificate.w]
  have hNew : (1:ℝ)/(2:ℝ)^46 ≤ (Certificate.newRim:ℝ) := by
    norm_num [Certificate.newRim, Certificate.rim, Certificate.w,
      Certificate.Q, Certificate.sqrtRellich, Certificate.eps, Certificate.delta]
  exact ⟨rim_entropy_bound ho ho₂ ho0 hOld hoArea hoMass hoMoment,
    rim_entropy_bound hn hn₂ hn0 hNew hnArea hnMass hnMoment⟩

/-- Add the period averaging errors to the projected core comparison.
The old core mass is the actual integrated pre-site flux. -/
theorem core_after_period_average
    {oldMass modelMass newMass oldEntropy modelEntropy newEntropy : ℝ}
    (hMassTrace : |newMass-modelMass| ≤
      2*(Certificate.Q:ℝ)+2048*(Certificate.J:ℝ))
    (hEntropyTrace : |newEntropy-modelEntropy| ≤
      2*(10*(Certificate.Q:ℝ)+128*(Certificate.Q:ℝ)^2)+2^15*(Certificate.J:ℝ))
    (hMassPeriod : |modelMass-oldMass| ≤ (Certificate.P:ℝ))
    (hEntropyPeriod : modelEntropy-oldEntropy ≤
      -(Certificate.periodGain:ℝ)*oldMass+(Certificate.P:ℝ)) :
    |newMass-oldMass| ≤ (Certificate.coreMass:ℝ) ∧
    newEntropy-oldEntropy ≤ -(Certificate.periodGain:ℝ)*oldMass+(Certificate.coreEntropy:ℝ) := by
  constructor
  · have h := abs_add_le (newMass-modelMass) (modelMass-oldMass)
    rw [show newMass-modelMass+(modelMass-oldMass) = newMass-oldMass by ring] at h
    unfold Certificate.coreMass
    push_cast
    linarith only [h, hMassTrace, hMassPeriod]
  · have h := (le_abs_self (newEntropy-modelEntropy)).trans hEntropyTrace
    unfold Certificate.coreEntropy
    push_cast
    linarith only [h, hEntropyPeriod]

/-- For actual old and replacement patch masses expressed as core plus
rim, the loss bound is in the same normalization as the shared densities. -/
theorem patch_mass_for_near
    {oldPatch newPatch scale oldCore newCore oldRimMass newRimMass : ℝ} (hScale : 0 < scale)
    (hOld : oldPatch = scale*(oldCore+oldRimMass))
    (hNew : newPatch = scale*(newCore+newRimMass))
    (hCore : |newCore-oldCore| ≤ (Certificate.coreMass:ℝ))
    (hOldRim : oldRimMass ≤ (Certificate.oldRim:ℝ))
    (hNewRim : 0 ≤ newRimMass) :
    oldPatch - newPatch ≤ scale*((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) := by
  have hRim : 0 ≤ (Certificate.newRim:ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.newRim by decide +kernel)
  have hCore' := (neg_abs_le (newCore-oldCore)).trans' (neg_le_neg hCore)
  rw [hOld, hNew, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [hCore', hOldRim, hNewRim, hRim]) hScale.le

/-- The explicit shared-near entropy bound for the nested Brownian site.
Patch decompositions and density equalities come from the actual surfaces,
and the gain and its sign follow from nested planar continuation. -/
theorem certified_shared_near_entropy {n : ℕ} {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hOutward : upperHalfSpace n ⊆ D) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : MeasurableSet Q) (hFin : volume Q < ∞)
    (hOut : ∀ x ∉ Q, planeEmbed x ∉ U)
    {near : Set (Ambient (n+1))} (hNear : MeasurableSet near)
    (hShared : near ⊆ frontier D ∩ frontier U)
    {σ : Measure (Ambient (n+1))} {scale : ℝ} (hScale : 0 < scale)
    {old new : Ambient (n+1) → ℝ}
    (hOld : Integrable old σ) (hNew : Integrable new σ)
    (hOld0 : 0 ≤ᵐ[σ] old) (hNew0 : 0 ≤ᵐ[σ] new)
    (hOldDensity : (restrictedEntranceMeasure hD Q).restrict near =
      σ.withDensity (fun x => ENNReal.ofReal (scale * old x)))
    (hNewDensity : (restrictedEntranceMeasure hU Q).restrict near =
      σ.withDensity (fun x => ENNReal.ofReal (scale * new x)))
    (hNew₂ : Integrable (fun x => (new x)^2) σ)
    (hEntropy : Integrable (fun x => fluxEntropy (new x) - fluxEntropy (old x)) σ)
    (hMoment : (∫ x, (new x)^2 ∂σ) ≤ (2:ℝ)^48)
    {oldCore newCore oldRimMass newRimMass : ℝ}
    (hOldPatch : (planarEntranceMeasure hD).real (frontier D \ frontier U) =
      scale*(oldCore+oldRimMass))
    (hNewPatch : (planarEntranceMeasure hU).real (frontier U \ frontier D) =
      scale*(newCore+newRimMass))
    (hCore : |newCore-oldCore| ≤ (Certificate.coreMass:ℝ))
    (hOldRim : oldRimMass ≤ (Certificate.oldRim:ℝ)) (hNewRim : 0 ≤ newRimMass) :
    (∫ x, fluxEntropy (new x) - fluxEntropy (old x) ∂σ) ≤
      77 * max ((1:ℝ)/(2:ℝ)^27) ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) := by
  obtain ⟨hMono, hMass⟩ := shared_near_of_planar_balance hD hU hOutward hSub hLower hQ hFin
    hOut hNear hShared hScale hOld hNew hOld0 hNew0 hOldDensity hNewDensity
    (patch_mass_for_near hScale hOldPatch hNewPatch hCore hOldRim hNewRim)
  exact shared_near_entropy_bound hOld hNew hNew₂ hEntropy hOld0 hMono hMass hMoment

def farCost : ℚ := 2^29*Certificate.eps*(2+2^24)

/-- Combine the physical core, rim and near-shared estimates with a
separately supplied far-shared contribution. This is the site decrement
in the normalized units of the trace estimates. -/
theorem normalized_site_decrement {m coreChange oldRimEntropy newRimEntropy nearChange farChange : ℝ}
    (hCore : coreChange ≤ -(Certificate.periodGain:ℝ)*m+(Certificate.coreEntropy:ℝ))
    (hOld : |oldRimEntropy| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ))
    (hNew : |newRimEntropy| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ))
    (hNear : nearChange ≤
      77 * max ((1:ℝ)/(2:ℝ)^27) ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)))
    (hFar : farChange ≤ (farCost:ℝ)) (hLower : (Certificate.aMin:ℝ) ≤ m) :
    ((Certificate.periodGain:ℝ)-(Certificate.errorCap:ℝ)/(Certificate.aMin:ℝ))*m ≤
      -(coreChange+newRimEntropy-oldRimEntropy+nearChange+farChange) := by
  have hCost : (Certificate.entropyCost:ℝ) < (Certificate.errorCap:ℝ) := by
    exact_mod_cast Certificate.entropy_cost_bound.2.1
  have hCostFormula : (Certificate.entropyCost:ℝ) =
      (Certificate.coreEntropy:ℝ)+2*(Certificate.rim:ℝ)+
        90*((Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ))+
        77*max ((1:ℝ)/(2:ℝ)^27) ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ))+
        (farCost:ℝ) := by
    unfold Certificate.entropyCost farCost
    push_cast
    rfl
  have hAbsOld := (neg_abs_le oldRimEntropy).trans' (neg_le_neg hOld)
  have hAbsNew := (le_abs_self newRimEntropy).trans hNew
  have hScale : (Certificate.errorCap:ℝ) ≤
      (Certificate.errorCap:ℝ)/(Certificate.aMin:ℝ)*m := by
    have h := mul_le_mul_of_nonneg_left hLower
      (show 0 ≤ (Certificate.errorCap:ℝ)/(Certificate.aMin:ℝ) by norm_num [Certificate.errorCap, Certificate.aMin])
    rw [div_mul_cancel₀ _ (by norm_num [Certificate.aMin] : (Certificate.aMin:ℝ) ≠ 0)] at h
    exact h
  rw [hCostFormula] at hCost
  linarith only [hCost, hScale, hCore, hAbsOld, hAbsNew, hNear, hFar]

/-- Restore the physical central derivative. The signed mass identity
cancels the logarithmic term even when only the difference is integrable
on the shared boundary. -/
theorem signed_site_decrement_rescale
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (σ : Measure X) (σOld : Measure Y) (σNew : Measure Z) {scale d : ℝ} (hScale : 0 < scale)
    {old new : X → ℝ} {removed : Y → ℝ} {replacement : Z → ℝ}
    (hSharedMass : Integrable (fun x => new x-old x) σ)
    (hSharedEntropy : Integrable (fun x => fluxEntropy (new x)-fluxEntropy (old x)) σ)
    (hOldMass : Integrable removed σOld)
    (hOldEntropy : Integrable (fun x => fluxEntropy (removed x)) σOld)
    (hNewMass : Integrable replacement σNew)
    (hNewEntropy : Integrable (fun x => fluxEntropy (replacement x)) σNew)
    (hBalance : (∫ x, removed x ∂σOld) - (∫ x, replacement x ∂σNew) =
      ∫ x, new x-old x ∂σ)
    (hDecrement : d ≤ -((∫ x, fluxEntropy (new x)-fluxEntropy (old x) ∂σ) +
      (∫ x, fluxEntropy (replacement x) ∂σNew) - (∫ x, fluxEntropy (removed x) ∂σOld))) :
    scale*d ≤ -((∫ x, fluxEntropy (scale*new x)-fluxEntropy (scale*old x) ∂σ) +
      (∫ x, fluxEntropy (scale*replacement x) ∂σNew) -
      (∫ x, fluxEntropy (scale*removed x) ∂σOld)) := by
  rw [signedFluxEntropy_rescale_cancel σ σOld σNew hScale hSharedMass hSharedEntropy
    hOldMass hOldEntropy hNewMass hNewEntropy hBalance, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hDecrement hScale.le

end CertifiedSite

end ABG4.PhysicalEntropyNear
