module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Power comparison and discrete relative information

The power comparison and log-likelihood bounds are adapted from
`abg5-growing-wolff-excess-lean/ABG5/EntropyDefect.lean`
(SHA-256 `504603b5e90a1569fec2125fb05c9693715b0b5402dec98067b6ee6fc3b41db9`).
The discrete comparison uses the Radon–Nikodym identity on positive-mass atoms.
-/

@[expose] public section

namespace Harmonic

open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The upper power comparison for all measurable events, in the real-mass
convention used for rooted address and future laws. -/
def MeasurePowerBound (μ ν : Measure X) (C a : ℝ) : Prop :=
  ∀ E : Set X, MeasurableSet E → μ.real E ≤ C * (ν.real E) ^ a

theorem MeasurePowerBound.absolutelyContinuous {μ ν : Measure X} [IsFiniteMeasure μ]
    {C a : ℝ} (h : MeasurePowerBound μ ν C a) (ha : 0 < a) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hzero => ?_
  have hmass := h E hE
  simp only [measureReal_def, hzero, ENNReal.toReal_zero, Real.zero_rpow ha.ne', mul_zero] at hmass
  exact ((ENNReal.toReal_eq_zero_iff (μ E)).mp (le_antisymm hmass ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

theorem MeasurePowerBound.map {μ ν : Measure X} {C a : ℝ}
    (h : MeasurePowerBound μ ν C a) {f : X → Y} (hf : Measurable f) :
    MeasurePowerBound (μ.map f) (ν.map f) C a := by
  intro E hE
  simpa only [map_measureReal_apply hf hE] using h (f ⁻¹' E) (hf hE)

/-- A high-likelihood event has reference mass at most its observed mass
times the inverse likelihood threshold. -/
private theorem llr_upper_referenceMass {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {t : ℝ} (ht : 0 ≤ t) :
    ν.real {x | t < llr μ ν x} ≤ μ.real {x | t < llr μ ν x} * exp (-t) := by
  let E := {x | t < llr μ ν x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_llr μ ν)
  have hpoint (x : X) (hx : x ∈ E) : exp t ≤ (μ.rnDeriv ν x).toReal := by
    change t < log (μ.rnDeriv ν x).toReal at hx
    have hpos : 0 < (μ.rnDeriv ν x).toReal := by
      refine ENNReal.toReal_nonneg.lt_of_ne' fun hzero => ?_
      rw [hzero, Real.log_zero] at hx
      exact ht.not_gt hx
    exact ((Real.lt_log_iff_exp_lt hpos).mp hx).le
  have hint : exp t * ν.real E ≤ μ.real E := by
    rw [← Measure.setIntegral_toReal_rnDeriv hμν E]
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      (setIntegral_mono_on (μ := ν) (f := fun _ : X => exp t)
        (g := fun x => (μ.rnDeriv ν x).toReal) (integrableOn_const (by finiteness))
        Measure.integrable_toReal_rnDeriv.integrableOn hE hpoint)
  change ν.real E ≤ μ.real E * exp (-t)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hint)

/-- The negative log-likelihood tail is bounded without a power comparison. -/
theorem llr_lower_tail {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (t : ℝ) :
    μ.real {x | llr μ ν x < -t} ≤ exp (-t) := by
  let E := {x | llr μ ν x < -t}
  have hE : MeasurableSet E := measurableSet_lt (measurable_llr μ ν) measurable_const
  have hpoint (x : X) (hx : x ∈ E) : (μ.rnDeriv ν x).toReal ≤ exp (-t) := by
    change log (μ.rnDeriv ν x).toReal < -t at hx
    have hnonneg : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    rcases hnonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact (Real.exp_pos _).le
    · exact ((Real.log_lt_iff_lt_exp hpos).mp hx).le
  have hint : μ.real E ≤ exp (-t) * ν.real E := by
    rw [← Measure.setIntegral_toReal_rnDeriv hμν E]
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      (setIntegral_mono_on (μ := ν) (f := fun x => (μ.rnDeriv ν x).toReal)
        (g := fun _ : X => exp (-t)) Measure.integrable_toReal_rnDeriv.integrableOn
        (integrableOn_const (by finiteness)) hE hpoint)
  exact hint.trans (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one)

private theorem solve_power_tail {m n C a t : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (hpow : m ≤ C * n ^ a) (href : n ≤ m * exp (-t)) :
    m ≤ C ^ (1 / (1 - a)) * exp (-a * t / (1 - a)) := by
  rcases hm.eq_or_lt with hm0 | hmpos
  · rw [← hm0]
    positivity
  have hp : m ≤ C * (m * exp (-t)) ^ a :=
    hpow.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn href ha.le) hC)
  rw [Real.mul_rpow hm (Real.exp_pos _).le, ← Real.exp_mul] at hp
  have hp' : m ^ (1-a) ≤ C * exp (-t * a) := by
    rw [Real.rpow_sub hmpos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hmpos a)]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
  have he : 0 < 1 - a := sub_pos.mpr ha'
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hp'
    (show 0 ≤ 1 / (1-a) by positivity)
  rw [← Real.rpow_mul hm, show (1-a) * (1 / (1-a)) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul] at hr
  have harg : -t * a * (1 / (1-a)) = -a * t / (1-a) := by ring
  rwa [harg] at hr

/-- A genuine upper power comparison gives an exponential positive
log-likelihood tail under the observed law. -/
theorem MeasurePowerBound.llr_upper_tail {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C a : ℝ}
    (h : MeasurePowerBound μ ν C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {x | t < llr μ ν x} ≤ C ^ (1 / (1 - a)) * exp (-a * t / (1 - a)) := by
  apply solve_power_tail ENNReal.toReal_nonneg ENNReal.toReal_nonneg hC ha ha'
  · exact h _ (measurableSet_lt measurable_const (measurable_llr μ ν))
  · exact llr_upper_referenceMass (h.absolutelyContinuous ha) ht

private theorem firstMoment_le_of_tail {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {g : ℝ → ℝ} (hg : Measurable g)
    (hgint : IntegrableOn g (Ioi 0))
    (hbound : ∀ t ∈ Ioi (0 : ℝ), μ.real {x | t < f x} ≤ g t) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ t in Ioi 0, g t := by
  let tail (t : ℝ) := μ.real {x | t < f x}
  have htail_meas : Measurable tail :=
    (Antitone.measurable (f := fun t : ℝ => μ {x | t < f x})
      (fun _ _ h => measure_mono (fun _ hx => h.trans_lt hx))).ennreal_toReal
  have htail_int : IntegrableOn tail (Ioi 0) := by
    refine hgint.mono' htail_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hn : 0 ≤ tail t := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hbound t ht
  have hfint : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hf₀)).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hf₀) hf.aemeasurable]
    apply lt_of_le_of_lt (setLIntegral_mono hg.ennreal_ofReal ?_)
      (hgint.lintegral_lt_top)
    intro t ht
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | t < f x})]
    exact ENNReal.ofReal_le_ofReal (hbound t ht)
  refine ⟨hfint, ?_⟩
  rw [hfint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hf₀)]
  exact setIntegral_mono_on htail_int hgint measurableSet_Ioi hbound

/-- The first absolute log-likelihood moment is bounded by constants shared
by every pair of probability laws with the same upper power comparison. -/
theorem MeasurePowerBound.llr_firstMoment {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C a : ℝ}
    (h : MeasurePowerBound μ ν C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1) :
    Integrable (llr μ ν) μ ∧
      (∫ x, |llr μ ν x| ∂μ) ≤ C ^ (1 / (1 - a)) / (a / (1 - a)) + 1 := by
  let K := C ^ (1 / (1-a))
  let rate := a/(1-a)
  let g (t : ℝ) := K * exp (-rate * t) + exp (-1 * t)
  have hrate : 0 < rate := div_pos ha (sub_pos.mpr ha')
  have hg1 : IntegrableOn (fun t : ℝ => K * exp (-rate * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate) 0).const_mul _
  have hg2 : IntegrableOn (fun t : ℝ => exp (-1 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos zero_lt_one) 0
  have hint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : μ.real {x | t < |llr μ ν x|} ≤ g t := by
    have hunion : {x | t < |llr μ ν x|} =
        {x | t < llr μ ν x} ∪ {x | llr μ ν x < -t} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    have harg : -a * t / (1 - a) = -rate * t := by dsimp [rate]; ring
    rw [hunion]
    calc
      _ ≤ μ.real {x | t < llr μ ν x} + μ.real {x | llr μ ν x < -t} :=
        measureReal_union_le _ _
      _ ≤ g t := by
        dsimp [g, K]
        have hup := h.llr_upper_tail hC ha ha' t ht.le
        rw [harg] at hup
        simpa only [neg_one_mul] using add_le_add hup (llr_lower_tail (h.absolutelyContinuous ha) t)
  obtain ⟨hm, hmean⟩ := firstMoment_le_of_tail (μ := μ) (f := fun x => |llr μ ν x|)
    (continuous_abs.measurable.comp (measurable_llr μ ν))
    (fun _ => abs_nonneg _) (g := g) (by dsimp [g]; fun_prop)
    (hg1.add hg2) hint
  refine ⟨(integrable_norm_iff (stronglyMeasurable_llr μ ν).aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using hm), hmean.trans_eq ?_⟩
  dsimp [g]
  rw [integral_add hg1 hg2, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hrate),
    integral_exp_mul_Ioi (neg_neg_of_pos (zero_lt_one : (0 : ℝ) < 1))]
  simp [K, rate, div_eq_mul_inv]

/-- The Kullback–Leibler divergence of probability laws is finite with a
uniform upper bound under the power comparison. -/
theorem MeasurePowerBound.klDiv_le {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C a : ℝ}
    (h : MeasurePowerBound μ ν C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1) :
    InformationTheory.klDiv μ ν ≤ ENNReal.ofReal (C ^ (1 / (1 - a)) / (a / (1 - a)) + 1) := by
  obtain ⟨hi, hm⟩ := h.llr_firstMoment hC ha ha'
  have hac := h.absolutelyContinuous ha
  rw [← ENNReal.ofReal_toReal (InformationTheory.klDiv_ne_top hac hi)]
  apply ENNReal.ofReal_le_ofReal
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  exact (integral_mono hi hi.abs (fun x => le_abs_self _)).trans hm

/-- A finite measure on a countable word space is carried by its positive atoms. -/
theorem ae_singleton_mass_pos {μ : Measure X}
    [IsFiniteMeasure μ] [MeasurableSingletonClass X] [Countable X] :
    ∀ᵐ x ∂μ, 0 < μ.real {x} := by
  have hnull : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
    rw [ae_iff]
    let Z := {x : X | μ {x} = 0}
    have he : {x : X | ¬ μ {x} ≠ 0} = ⋃ z : Z, ({z.val} : Set X) := by
      ext x
      simp [Z]
    rw [he]
    exact measure_iUnion_null fun z => z.property
  filter_upwards [hnull] with x hx using ENNReal.toReal_pos hx (measure_ne_top μ {x})

private theorem ae_discrete_llr {P R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure R]
    [MeasurableSingletonClass X] [Countable X] (hPR : P ≪ R) :
    llr P R =ᵐ[P] fun w => -Real.log (R.real {w}) - -Real.log (P.real {w}) := by
  filter_upwards [ae_singleton_mass_pos (μ := P)] with w hP
  have hR : R.real {w} ≠ 0 := by
    intro hzero
    have hzero' := ((ENNReal.toReal_eq_zero_iff (R {w})).mp hzero).resolve_right
      (measure_ne_top _ _)
    exact hP.ne' (by simp [measureReal_def, hPR hzero'])
  have hmass := Measure.setIntegral_toReal_rnDeriv hPR {w}
  rw [integral_singleton, smul_eq_mul] at hmass
  have hquot : (P.rnDeriv R w).toReal = P.real {w} / R.real {w} :=
    (eq_div_iff hR).mpr (by simpa only [mul_comm] using hmass)
  change llr P R w = _
  rw [llr, hquot, Real.log_div hP.ne' hR]
  ring

/-- Under the power comparison, integrable rooted information implies integrable
self-information. The difference of their expectations is the relative entropy. -/
theorem MeasurePowerBound.discrete_information_eq_klDiv {P R : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [MeasurableSingletonClass X] [Countable X]
    {C a : ℝ} (h : MeasurePowerBound P R C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (hroot : Integrable (fun w => -Real.log (R.real {w})) P) :
    Integrable (fun w => -Real.log (P.real {w})) P ∧
      (∫ w, -Real.log (R.real {w}) ∂P) - (∫ w, -Real.log (P.real {w}) ∂P) =
        (InformationTheory.klDiv P R).toReal := by
  have hPR := h.absolutelyContinuous ha
  have hllr := (h.llr_firstMoment hC ha ha').1
  have hae := ae_discrete_llr hPR
  have hown : Integrable (fun w => -Real.log (P.real {w})) P :=
    (hroot.sub hllr).congr (by
      filter_upwards [hae] with w hw
      change -Real.log (R.real {w}) - llr P R w = -Real.log (P.real {w})
      rw [hw]
      ring)
  refine ⟨hown, ?_⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq hPR (by simp), integral_congr_ae hae,
    integral_sub hroot hown]

/-- The mean rooted information differs from the mean self-information by a
constant depending only on the power comparison. -/
theorem MeasurePowerBound.discrete_information {P R : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [MeasurableSingletonClass X] [Countable X]
    {C a : ℝ} (h : MeasurePowerBound P R C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (hroot : Integrable (fun w => -Real.log (R.real {w})) P) :
    Integrable (fun w => -Real.log (P.real {w})) P ∧
      |(∫ w, -Real.log (R.real {w}) ∂P) - (∫ w, -Real.log (P.real {w}) ∂P)| ≤
        C ^ (1 / (1 - a)) / (a / (1 - a)) + 1 := by
  obtain ⟨hown, heq⟩ := h.discrete_information_eq_klDiv hC ha ha' hroot
  refine ⟨hown, ?_⟩
  rw [heq, abs_of_nonneg ENNReal.toReal_nonneg]
  have hbound := h.klDiv_le hC ha ha'
  have hpos : 0 ≤ C ^ (1 / (1 - a)) / (a / (1 - a)) + 1 := by positivity
  simpa only [ENNReal.toReal_ofReal hpos] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end Harmonic
