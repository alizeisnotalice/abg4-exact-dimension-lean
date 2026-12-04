module

public import Harmonic.KilledReversibility

/-!
# Signed occupation of killed Euclidean Brownian motion

Nonnegative reversibility gives almost-everywhere absolute occupation finiteness
and a real-valued integrated identity against a weighted pole measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Harmonic

noncomputable section

/-- The real killed occupation is the difference of the two nonnegative occupations. -/
def killedOccupationReal {n : ℕ} (D : Set (Ambient n)) (F : Ambient n → ℝ)
    (x : Ambient n) : ℝ :=
  (killedOccupation D (fun y => ENNReal.ofReal (F y)) x).toReal -
    (killedOccupation D (fun y => ENNReal.ofReal (-F y)) x).toReal

theorem measurable_killedOccupation {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) : Measurable (killedOccupation D g) := by
  have hEq : killedOccupation D g = fun x =>
      ∫⁻ r in Ici (0 : ℝ), killedTransition D r.toNNReal g x := by
    funext x
    exact killedOccupation_eq_lintegral_transition hD hg x
  rw [hEq]
  have hPair : Measurable (fun p : Ambient n × ℝ => (p.2.toNNReal, p.1)) :=
    measurable_snd.real_toNNReal.prodMk measurable_fst
  exact ((measurable_killedTransition hD hg).comp hPair).lintegral_prod_right'

theorem measurable_killedOccupationReal {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {F : Ambient n → ℝ} (hF : Measurable F) : Measurable (killedOccupationReal D F) :=
  (measurable_killedOccupation hD hF.ennreal_ofReal).ennreal_toReal.sub
    (measurable_killedOccupation hD hF.neg.ennreal_ofReal).ennreal_toReal

private theorem lintegral_killedOccupation_withDensity_finite {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {ρ : Ambient n → ℝ} (hρ : Measurable ρ)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g)
    (hgi : (∫⁻ x, g x) < ∞)
    (hK : ∃ C : ℝ≥0, ∀ x, killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x ≤ ↑C) :
    (∫⁻ x, killedOccupation D g x ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y)))) =
        (∫⁻ x, g x * killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x) ∧
      (∫⁻ x, g x * killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x) < ∞ := by
  refine ⟨?_, ?_⟩
  · rw [lintegral_withDensity_eq_lintegral_mul _ hρ.ennreal_ofReal
      (measurable_killedOccupation hD hg)]
    exact lintegral_killedOccupation_swap hD hρ.ennreal_ofReal hg
  · obtain ⟨C, hC⟩ := hK
    calc
      (∫⁻ x, g x * killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x)
          ≤ ∫⁻ x, g x * (C : ℝ≥0∞) := lintegral_mono fun x => mul_le_mul_right (hC x) _
      _ = (∫⁻ x, g x) * (C : ℝ≥0∞) := lintegral_mul_const _ hg
      _ < ∞ := ENNReal.mul_lt_top hgi ENNReal.coe_lt_top

/-- Absolute occupation is finite at almost every pole under the weighted measure. -/
theorem ae_killedOccupation_abs_lt_top {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {ρ F : Ambient n → ℝ} (hρ : Measurable ρ) (hF : Measurable F)
    (hFi : Integrable F volume)
    (hK : ∃ C : ℝ≥0, ∀ x, killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x ≤ ↑C) :
    ∀ᵐ x ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y))),
      killedOccupation D (fun y => ENNReal.ofReal |F y|) x < ∞ := by
  have hgi : (∫⁻ x, ENNReal.ofReal |F x|) < ∞ := by
    simpa only [← Real.eNorm_eq_ofReal_abs] using
      hasFiniteIntegral_iff_eNorm.mp hFi.hasFiniteIntegral
  have hm : Measurable (fun x => ENNReal.ofReal |F x|) :=
    (continuous_abs.measurable.comp hF).ennreal_ofReal
  have h := lintegral_killedOccupation_withDensity_finite hD hρ hm hgi hK
  exact ae_lt_top (measurable_killedOccupation hD hm)
    ((h.1.trans_lt h.2).ne)

private theorem killedOccupation_toReal_aux {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {ρ : Ambient n → ℝ} (hρ : Measurable ρ)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g)
    (hgi : (∫⁻ x, g x) < ∞)
    (hK : ∃ C : ℝ≥0, ∀ x, killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x ≤ ↑C) :
    Integrable (fun x => (killedOccupation D g x).toReal)
        (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) ∧
      Integrable (fun x => (g x).toReal *
        (killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x).toReal) volume ∧
      (∫ x, (killedOccupation D g x).toReal ∂(volume.withDensity
        (fun y => ENNReal.ofReal (ρ y)))) =
        ∫ x, (g x).toReal * (killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x).toReal := by
  have h := lintegral_killedOccupation_withDensity_finite hD hρ hg hgi hK
  have hL := (h.1.trans_lt h.2).ne
  have hmL := measurable_killedOccupation hD hg
  have hmR := hg.fun_mul (measurable_killedOccupation hD hρ.ennreal_ofReal)
  refine ⟨integrable_toReal_of_lintegral_ne_top hmL.aemeasurable hL, ?_, ?_⟩
  · simpa only [ENNReal.toReal_mul] using
      integrable_toReal_of_lintegral_ne_top hmR.aemeasurable h.2.ne
  · simp_rw [← ENNReal.toReal_mul]
    rw [integral_toReal hmL.aemeasurable (ae_lt_top hmL hL),
      integral_toReal hmR.aemeasurable (ae_lt_top hmR h.2.ne), h.1]

private theorem lintegral_ofReal_lt_top_of_integrable {n : ℕ} {F : Ambient n → ℝ}
    (hFi : Integrable F volume) : (∫⁻ x, ENNReal.ofReal (F x)) < ∞ :=
  (lintegral_mono fun x => Real.ofReal_le_eNorm (F x)).trans_lt (hasFiniteIntegral_iff_eNorm.mp hFi.hasFiniteIntegral)

theorem integrable_killedOccupationReal {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {ρ F : Ambient n → ℝ} (hρ : Measurable ρ) (hF : Measurable F)
    (hFi : Integrable F volume)
    (hK : ∃ C : ℝ≥0, ∀ x, killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x ≤ ↑C) :
    Integrable (killedOccupationReal D F) (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  have hP := killedOccupation_toReal_aux hD hρ hF.ennreal_ofReal
    (lintegral_ofReal_lt_top_of_integrable hFi) hK
  have hN := killedOccupation_toReal_aux hD hρ
    (g := fun y => ENNReal.ofReal (-F y)) hF.neg.ennreal_ofReal
    (lintegral_ofReal_lt_top_of_integrable hFi.neg) hK
  exact hP.1.sub hN.1

/-- The real killed occupation of an integrable payoff can be paired with a pole density
by transferring the occupation operator to that density. -/
theorem integral_killedOccupationReal_swap {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {ρ F : Ambient n → ℝ} (hρ : Measurable ρ) (hF : Measurable F)
    (hFi : Integrable F volume)
    (hK : ∃ C : ℝ≥0, ∀ x, killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x ≤ ↑C) :
    (∫ x, killedOccupationReal D F x ∂(volume.withDensity (fun y => ENNReal.ofReal (ρ y)))) =
      ∫ x, F x * (killedOccupation D (fun y => ENNReal.ofReal (ρ y)) x).toReal := by
  have hP := killedOccupation_toReal_aux hD hρ hF.ennreal_ofReal
    (lintegral_ofReal_lt_top_of_integrable hFi) hK
  have hN := killedOccupation_toReal_aux hD hρ
    (g := fun y => ENNReal.ofReal (-F y)) hF.neg.ennreal_ofReal
    (lintegral_ofReal_lt_top_of_integrable hFi.neg) hK
  unfold killedOccupationReal
  rw [integral_sub hP.1 hN.1, hP.2.2, hN.2.2, ← integral_sub hP.2.1 hN.2.1]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (F x) with hx | hx
  · rw [ENNReal.toReal_ofReal hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr hx), ENNReal.ofReal_of_nonpos hx,
      ENNReal.toReal_zero, zero_sub, neg_neg]

end

end Harmonic
