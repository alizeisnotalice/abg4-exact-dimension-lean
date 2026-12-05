module

public import ABG4.RellichR42FarFace
public import ABG4.RellichR42LiftCutoffs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace ABG4.Periodic

open ABG4.Rellich ABG4.TaperedGenerator Filter Function Harmonic InnerProductSpace
open ContinuousLinearMap MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Topology

noncomputable section

def r42FarRadialCutoff (c : Space) (a b : ℝ) (x : Space) : ℝ :=
  smoothstep ((‖x-c‖^2-a^2)/(b^2-a^2))

theorem r42FarRadialCutoff_contDiff (c : Space) (a b : ℝ) :
    ContDiff ℝ 2 (r42FarRadialCutoff c a b) :=
  smoothstep_contDiff.comp ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
    contDiff_const).div_const _)

theorem r42FarRadialCutoff_eq_one {c x : Space} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hx : x ∈ closedBall c a) : r42FarRadialCutoff c a b x = 1 := by
  apply smoothstep_of_nonpos
  have hr := mem_closedBall.mp hx
  rw [dist_eq_norm] at hr
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) ha).2 hr))
    (sub_nonneg.mpr ((sq_le_sq₀ ha (ha.trans hab.le)).2 hab.le))

theorem r42FarRadialCutoff_eq_zero {c x : Space} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ dist x c) : r42FarRadialCutoff c a b x = 0 := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hgap : 0 < b^2-a^2 := sub_pos.mpr ((sq_lt_sq₀ ha hb).2 hab)
  rw [dist_eq_norm] at hx
  apply smoothstep_of_one_le
  rw [le_div_iff₀ hgap, one_mul, sub_le_sub_iff_right]
  exact (sq_le_sq₀ hb (norm_nonneg _)).2 hx

theorem r42FarRadialCutoff_tsupport (c : Space) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tsupport (r42FarRadialCutoff c a b) ⊆ closedBall c b := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  apply hx
  have hxR : b < ‖x-c‖ := by
    exact lt_of_not_ge (fun h ↦ hn (mem_closedBall.mpr (by rwa [dist_eq_norm])))
  have hB : 0 ≤ b := ha.trans hab.le
  have hgap : 0 < b^2-a^2 := sub_pos.mpr ((sq_lt_sq₀ ha hB).2 hab)
  apply smoothstep_of_one_le
  rw [le_div_iff₀ hgap, one_mul, sub_le_sub_iff_right]
  exact ((sq_lt_sq₀ hB (norm_nonneg _)).2 hxR).le

theorem r42FarRadialCutoff_gradient (c : Space) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (x : Space) :
    ‖∇ (r42FarRadialCutoff c a b) x‖ ≤ (15/8)*(2*b)/(b^2-a^2) := by
  have hb : 0 ≤ b := ha.trans hab.le
  let s := b^2-a^2
  have hs : 0 < s := sub_pos.mpr ((sq_lt_sq₀ ha hb).2 hab)
  by_cases hx : x ∈ tsupport (r42FarRadialCutoff c a b)
  · have hxR := mem_closedBall.mp (r42FarRadialCutoff_tsupport c ha hab hx)
    rw [dist_eq_norm] at hxR
    let A := fun y : Space ↦ (‖y-c‖^2-a^2)/s
    have hNorm : HasFDerivAt (fun y : Space ↦ ‖y-c‖^2) (2 • innerSL ℝ (x-c)) x := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        ((hasStrictFDerivAt_norm_sq (x-c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c))
    have hd : HasFDerivAt A (s⁻¹ • (2 • innerSL ℝ (x-c))) x := by
      simpa only [A, div_eq_inv_mul] using (hNorm.sub_const (a^2)).const_mul s⁻¹
    have hf := ((smoothstep_contDiff.differentiable (by norm_num) (A x)).hasDerivAt.comp_hasFDerivAt x hd).fderiv
    change fderiv ℝ (r42FarRadialCutoff c a b) x = _ at hf
    rw [r42Norm_gradient_eq_fderiv, hf, norm_smul, norm_smul]
    have hh : ‖(2 : ℕ) • innerSL ℝ (x-c)‖ ≤ 2*b := by
      rw [two_nsmul]
      exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith only [hxR])
    simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    calc
      _ ≤ (15/8)*(s⁻¹*(2*b)) :=
        mul_le_mul (smoothstep_deriv_bound _) (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le))
          (by positivity) (by norm_num)
      _ = _ := by unfold s; ring
  · rw [gradient_zero_off_tsupport_bulk hx, norm_zero]
    exact div_nonneg (by positivity) hs.le

/-- Uniform far-cap Dirichlet energy after scaling by 32 in dimension
three. Used with the actual old profile and the old Green potential. -/
theorem r42_far_cap_energy
    {D : Set Space} {u : Space → ℝ} (data : SiteHarmonicData D u)
    (c : Space) {B : ℝ} (hB : 0 ≤ B)
    (hValue : ∀ x ∈ closedBall c (1/16), u x ≤ B) :
    IntegrableOn (fun x ↦ ‖∇ u x‖^2) (D ∩ closedBall c (3/128)) ∧
      (∫ x in D ∩ closedBall c (3/128), ‖∇ u x‖^2) ≤ 32*B^2 := by
  let ζ := r42FarRadialCutoff c (3/128) (1/16)
  let S := closedBall c (1/16)
  let Q := D ∩ closedBall c (3/128)
  have hζ : ContDiff ℝ 2 ζ := r42FarRadialCutoff_contDiff _ _ _
  have hζS : tsupport ζ ⊆ S := r42FarRadialCutoff_tsupport c (by norm_num) (by norm_num)
  have hζc : HasCompactSupport ζ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hζS
  have hζ0 : ∀ x, 0 ≤ ζ x := fun x ↦ (smoothstep_bounds _).1
  have hζ1 : ∀ x ∈ Q, ζ x = 1 := fun _ hx ↦ r42FarRadialCutoff_eq_one (by norm_num) (by norm_num) hx.2
  have hζGradient (x : Space) : ‖∇ ζ x‖ ≤ 72 :=
    (r42FarRadialCutoff_gradient c (by norm_num) (by norm_num) x).trans (by norm_num)
  have hVol : volume.real S ≤ (1:ℝ)/768 := by
    have h₁ : volume.real S = 4*Real.pi*(1/16:ℝ)^3/3 := by
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [h₁]
    linarith [Real.pi_lt_four]
  have hζBound : (∫ x, u x ^ 2 * ‖∇ ζ x‖ ^ 2) ≤ (B^2*72^2)/768 := by
    have hInt : Integrable (fun x ↦ u x ^ 2 * ‖∇ ζ x‖ ^ 2) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · have hGrad : Continuous (∇ ζ) := (toDual ℝ Space).symm.continuous.comp
          (hζ.continuous_fderiv (by norm_num))
        exact (data.continuous.pow 2).mul (hGrad.norm.pow 2)
      · apply hζc.mono'
        intro x hx
        by_contra hOff
        apply hx
        change u x ^ 2 * ‖∇ ζ x‖ ^ 2 = 0
        rw [gradient_zero_off_tsupport_bulk hOff, norm_zero]
        norm_num
    have hDom : Integrable (S.indicator (fun _ ↦ B^2*72^2)) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const measure_closedBall_lt_top.ne
    calc
      _ ≤ ∫ x, S.indicator (fun _ ↦ B^2*72^2) x := by
        apply integral_mono hInt hDom
        intro x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          exact mul_le_mul
            (pow_le_pow_left₀ (data.nonneg x) (hValue x hx) _)
            (pow_le_pow_left₀ (norm_nonneg _) (hζGradient x) _)
            (by positivity) (by positivity)
        · change u x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤ _
          rw [indicator_of_notMem hx, gradient_zero_off_tsupport_bulk (fun h ↦ hx (hζS h)),
            norm_zero]
          norm_num
      _ = (B^2*72^2)*volume.real S := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hVol (by positivity)).trans_eq (by ring)
  obtain ⟨hInt, hEnergy⟩ := caccioppoli_up_to_boundary data.isOpen data.harmonic data.continuous
    data.positive data.zero (hζ.of_le (by norm_num)) hζc hζ0
  have hQm := data.isOpen.measurableSet.inter (measurableSet_closedBall (x := c) (ε := (3/128:ℝ)))
  have hEq : EqOn (fun x ↦ ζ x ^ 2 * ‖∇ u x‖ ^ 2) (fun x ↦ ‖∇ u x‖^2) Q :=
    fun x hx ↦ by change ζ x ^ 2 * ‖∇ u x‖^2 = _; rw [hζ1 x hx]; simp
  refine ⟨(integrableOn_congr_fun hEq hQm).mp (hInt.mono_set inter_subset_left), ?_⟩
  rw [← setIntegral_congr_fun hQm hEq]
  refine (setIntegral_mono_set hInt (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun x (hx : x ∈ Q) ↦ hx.1)).trans (hEnergy.trans ?_)
  exact (mul_le_mul_of_nonneg_left hζBound (by norm_num)).trans (by nlinarith only [sq_nonneg B])

#print axioms r42_far_cap_energy

end

end ABG4.Periodic
