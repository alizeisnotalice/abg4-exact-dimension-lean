module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ABG5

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

/-- Upper power comparisons compose, including when the intermediate law
is the rooted reference and the final law is the stationary marginal. -/
theorem MeasurePowerBound.trans {μ ν η : Measure X} {C D a b : ℝ}
    (hμν : MeasurePowerBound μ ν C a) (hνη : MeasurePowerBound ν η D b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) :
    MeasurePowerBound μ η (C * D ^ a) (b * a) := by
  intro E hE
  calc
    μ.real E ≤ C * (ν.real E) ^ a := hμν E hE
    _ ≤ C * (D * (η.real E) ^ b) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg (hνη E hE) ha) hC
    _ = (C * D ^ a) * (η.real E) ^ (b * a) := by
      have hη : 0 ≤ η.real E := ENNReal.toReal_nonneg
      rw [Real.mul_rpow hD (Real.rpow_nonneg hη _), ← Real.rpow_mul hη, mul_assoc]

private theorem integrable_unitBound {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ x)] using h₁ x

/-- A uniform conditional event comparison implies the joint event
comparison against a product reference. Jensen's inequality applies to the
reference mass of the section of each joint event. -/
theorem MeasurePowerBound.compProd_prod {base : Measure X} [IsProbabilityMeasure base]
    {ν : Measure Y} [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ] {C a : ℝ}
    (h : ∀ᵐ x ∂base, MeasurePowerBound (κ x) ν C a)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    MeasurePowerBound (base ⊗ₘ κ) (base.prod ν) C a := by
  intro E hE
  let f (x : X) := ν.real (Prod.mk x ⁻¹' E)
  let g (x : X) := (κ x).real (Prod.mk x ⁻¹' E)
  have hfm : Measurable f := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hgm : Measurable g := (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal
  have hpow_cont := Real.continuous_rpow_const ha
  have hfi := integrable_unitBound (μ := base) hfm
    (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)
  have hgi := integrable_unitBound (μ := base) hgm
    (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)
  have hp_int : Integrable (fun x => f x ^ a) base := by
    apply integrable_unitBound (f := fun x => f x ^ a) (hpow_cont.measurable.comp hfm)
    · exact fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
    · intro x
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (x := f x) (y := 1) ENNReal.toReal_nonneg measureReal_le_one ha
  have hg : (base ⊗ₘ κ).real E = ∫ x, g x ∂base := by
    rw [measureReal_def, Measure.compProd_apply hE]
    exact (integral_toReal (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun x => (measure_ne_top (κ x) _).lt_top)).symm
  have hf : (base.prod ν).real E = ∫ x, f x ∂base := by
    rw [measureReal_def, Measure.prod_apply hE]
    exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun _ => (measure_ne_top ν _).lt_top)).symm
  have hjensen : (∫ x, f x ^ a ∂base) ≤ (∫ x, f x ∂base) ^ a :=
    (Real.concaveOn_rpow ha ha').le_map_integral hpow_cont.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hfi hp_int
  rw [hg, hf]
  calc
    (∫ x, g x ∂base) ≤ ∫ x, C * f x ^ a ∂base := by
      apply integral_mono_ae hgi (hp_int.const_mul _)
      filter_upwards [h] with x hx
      exact hx _ (measurable_prodMk_left hE)
    _ = C * (∫ x, f x ^ a ∂base) := integral_const_mul _ _
    _ ≤ C * (∫ x, f x ∂base) ^ a := mul_le_mul_of_nonneg_left hjensen hC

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

private theorem llr_singleton_weight {μ ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableSingletonClass Y]
    (hac : μ ≪ ν) (φ : ℝ → ℝ) (y : Y) :
    μ.real {y} * φ (llr μ ν y) =
      μ.real {y} * φ (log (μ.real {y} / ν.real {y})) := by
  by_cases hν : ν.real {y} = 0
  · have hν' := ((ENNReal.toReal_eq_zero_iff (ν {y})).mp hν).resolve_right
      (measure_ne_top _ _)
    have hμ : μ.real {y} = 0 := by simp [measureReal_def, hac hν']
    simp [hμ]
  · have hmass := Measure.setIntegral_toReal_rnDeriv hac {y}
    rw [integral_singleton, smul_eq_mul] at hmass
    have hquot : (μ.rnDeriv ν y).toReal = μ.real {y} / ν.real {y} :=
      (eq_div_iff hν).mpr (by simpa only [mul_comm] using hmass)
    rw [llr, hquot]

private theorem hasSum_weighted_llr {μ ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableSingletonClass Y] [Countable Y]
    (hac : μ ≪ ν) (φ : ℝ → ℝ) (hint : Integrable (fun y => φ (llr μ ν y)) μ) :
    HasSum (fun y => μ.real {y} * φ (log (μ.real {y} / ν.real {y})))
      (∫ y, φ (llr μ ν y) ∂μ) := by
  have hi : Integrable (fun y => φ (llr μ ν y)) (Measure.sum fun y => μ {y} • Measure.dirac y) := by
    rwa [Measure.sum_smul_dirac]
  have hs := hasSum_integral_measure hi
  rw [Measure.sum_smul_dirac] at hs
  convert hs using 1
  funext y
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ← measureReal_def,
    llr_singleton_weight hac]

/-- For a countable measurable partition, the absolute relative-information
series converges to the corresponding moment of the pushforward laws, with
the same bound for every partition. -/
theorem MeasurePowerBound.cylinder_firstMoment {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [MeasurableSingletonClass Y] [Countable Y]
    {C a : ℝ} (h : MeasurePowerBound μ ν C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    {f : X → Y} (hf : Measurable f) :
    HasSum (fun y => μ.real (f ⁻¹' {y}) * |log (μ.real (f ⁻¹' {y}) / ν.real (f ⁻¹' {y}))|)
      (∫ y, |llr (μ.map f) (ν.map f) y| ∂(μ.map f)) ∧
      (∫ y, |llr (μ.map f) (ν.map f) y| ∂(μ.map f)) ≤
        C ^ (1 / (1-a)) / (a / (1-a)) + 1 := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨hint, hmean⟩ := (h.map hf).llr_firstMoment hC ha ha'
  refine ⟨?_, hmean⟩
  simpa only [map_measureReal_apply hf (measurableSet_singleton _)] using
    (hasSum_weighted_llr ((h.map hf).absolutelyContinuous ha) abs hint.abs)

/-- The signed cylinder relative-information series is exactly the
Kullback–Leibler divergence of the pushforward laws. -/
theorem MeasurePowerBound.cylinder_klDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [MeasurableSingletonClass Y] [Countable Y]
    {C a : ℝ} (h : MeasurePowerBound μ ν C a) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    {f : X → Y} (hf : Measurable f) :
    HasSum (fun y => μ.real (f ⁻¹' {y}) * log (μ.real (f ⁻¹' {y}) / ν.real (f ⁻¹' {y})))
      (InformationTheory.klDiv (μ.map f) (ν.map f)).toReal ∧
      InformationTheory.klDiv (μ.map f) (ν.map f) ≤
        ENNReal.ofReal (C ^ (1 / (1-a)) / (a / (1-a)) + 1) := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hac := (h.map hf).absolutelyContinuous ha
  refine ⟨?_, (h.map hf).klDiv_le hC ha ha'⟩
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  have hint := ((h.map hf).llr_firstMoment hC ha ha').1
  simpa only [id_eq, map_measureReal_apply hf (measurableSet_singleton _)] using
    (hasSum_weighted_llr hac id hint)

/-- Discrete Shannon entropy in nats. For a countable alphabet, its finite
value is used with a summability hypothesis on the nonnegative series. -/
noncomputable def discreteMeasureEntropy (μ : Measure X) : ℝ :=
  ∑' x, Real.negMulLog (μ.real {x})

private theorem selfInformation_integrable {μ : Measure X} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass X] [Countable X]
    (h : Summable fun x => Real.negMulLog (μ.real {x})) :
    Integrable (fun x => -log (μ.real {x})) μ := by
  have hint : Integrable (fun x => -log (μ.real {x}))
      (Measure.sum fun x => μ {x} • Measure.dirac x) := by
    apply integrable_sum_dirac (fun x => measure_ne_top μ {x})
    convert h using 1
    funext x
    have hs : 0 ≤ -log (μ.real {x}) :=
      neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg measureReal_le_one)
    rw [Real.norm_eq_abs, abs_of_nonneg hs, ← measureReal_def, Real.negMulLog]
    ring
  rwa [Measure.sum_smul_dirac] at hint

private theorem discreteMeasureEntropy_eq_integral {μ : Measure X}
    [IsProbabilityMeasure μ] [MeasurableSingletonClass X] [Countable X]
    (h : Summable fun x => Real.negMulLog (μ.real {x})) :
    discreteMeasureEntropy μ = ∫ x, -log (μ.real {x}) ∂μ := by
  rw [integral_countable (selfInformation_integrable h)]
  unfold discreteMeasureEntropy
  congr 1
  funext x
  rw [smul_eq_mul, Real.negMulLog]
  ring

private theorem ae_singleton_mass_pos {μ : Measure X}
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

private theorem productMarginals_llr {μ : Measure (X × Y)}
    [IsProbabilityMeasure μ] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [Countable X] [Countable Y] (hac : μ ≪ μ.fst.prod μ.snd) :
    llr μ (μ.fst.prod μ.snd) =ᵐ[μ] fun z =>
      -log (μ.fst.real {z.1}) + -log (μ.snd.real {z.2}) - -log (μ.real {z}) := by
  filter_upwards [ae_singleton_mass_pos (μ := μ)] with z hz
  let ν := μ.fst.prod μ.snd
  have hν : ν.real {z} ≠ 0 := by
    intro hzero
    have hzero' := ((ENNReal.toReal_eq_zero_iff (ν {z})).mp hzero).resolve_right
      (measure_ne_top _ _)
    exact hz.ne' (by simp [measureReal_def, hac hzero'])
  have hsingle : ({z} : Set (X × Y)) = {z.1} ×ˢ {z.2} := by
    ext w
    simp [Prod.ext_iff]
  have hprod : ν.real {z} = μ.fst.real {z.1} * μ.snd.real {z.2} := by
    simp only [ν, hsingle, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hmarg : μ.fst.real {z.1} * μ.snd.real {z.2} ≠ 0 := hprod ▸ hν
  have heq : llr μ ν z = log (μ.real {z} / ν.real {z}) :=
    mul_left_cancel₀ hz.ne' (llr_singleton_weight hac id z)
  change llr μ ν z = _
  rw [heq, Real.log_div hz.ne' hν, hprod,
    Real.log_mul (left_ne_zero_of_mul hmarg) (right_ne_zero_of_mul hmarg)]
  ring

/-- For two countable blocks with finite entropies, the Shannon entropy
defect equals the relative information against the product of their
marginals, and a power comparison gives a block-length-independent bound. -/
theorem MeasurePowerBound.entropy_defect {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    {C a : ℝ} (h : MeasurePowerBound μ (μ.fst.prod μ.snd) C a)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (hfst : Summable fun x => Real.negMulLog (μ.fst.real {x}))
    (hsnd : Summable fun y => Real.negMulLog (μ.snd.real {y}))
    (hjoint : Summable fun z => Real.negMulLog (μ.real {z})) :
    discreteMeasureEntropy μ.fst + discreteMeasureEntropy μ.snd - discreteMeasureEntropy μ =
      (InformationTheory.klDiv μ (μ.fst.prod μ.snd)).toReal ∧
    0 ≤ discreteMeasureEntropy μ.fst + discreteMeasureEntropy μ.snd - discreteMeasureEntropy μ ∧
    discreteMeasureEntropy μ.fst + discreteMeasureEntropy μ.snd - discreteMeasureEntropy μ ≤
      C ^ (1 / (1-a)) / (a / (1-a)) + 1 := by
  let ν := μ.fst.prod μ.snd
  have hac : μ ≪ ν := h.absolutelyContinuous ha
  have hfst_int := selfInformation_integrable hfst
  have hsnd_int := selfInformation_integrable hsnd
  have hjoint_int := selfInformation_integrable hjoint
  have hfirst : Integrable (fun z : X × Y => -log (μ.fst.real {z.1})) μ :=
    hfst_int.comp_aemeasurable measurable_fst.aemeasurable
  have hsecond : Integrable (fun z : X × Y => -log (μ.snd.real {z.2})) μ :=
    hsnd_int.comp_aemeasurable measurable_snd.aemeasurable
  have hfirstSecond : Integrable (fun z : X × Y =>
      -log (μ.fst.real {z.1}) + -log (μ.snd.real {z.2})) μ :=
    hfirst.add hsecond
  have hfirst_eq : (∫ x, -log (μ.fst.real {x}) ∂μ.fst) =
      ∫ z : X × Y, -log (μ.fst.real {z.1}) ∂μ :=
    integral_map measurable_fst.aemeasurable hfst_int.aestronglyMeasurable
  have hsecond_eq : (∫ y, -log (μ.snd.real {y}) ∂μ.snd) =
      ∫ z : X × Y, -log (μ.snd.real {z.2}) ∂μ :=
    integral_map measurable_snd.aemeasurable hsnd_int.aestronglyMeasurable
  have heq : discreteMeasureEntropy μ.fst + discreteMeasureEntropy μ.snd - discreteMeasureEntropy μ =
      (InformationTheory.klDiv μ ν).toReal := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp [ν]),
      integral_congr_ae (productMarginals_llr hac), integral_sub hfirstSecond hjoint_int,
      integral_add hfirst hsecond, ← hfirst_eq, ← hsecond_eq,
      ← discreteMeasureEntropy_eq_integral hfst, ← discreteMeasureEntropy_eq_integral hsnd,
      ← discreteMeasureEntropy_eq_integral hjoint]
  refine ⟨heq, heq ▸ ENNReal.toReal_nonneg, ?_⟩
  rw [heq]
  have hbound := h.klDiv_le hC ha ha'
  have hpos : 0 ≤ C ^ (1 / (1-a)) / (a / (1-a)) + 1 := by positivity
  simpa only [ENNReal.toReal_ofReal hpos] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- A rooted upper comparison for the conditional future and a reverse
comparison from the root to the future marginal give the Shannon entropy
defect bound. Composing the power comparisons uses exponent `a * a`. -/
theorem entropy_defect_of_rooted_kernel {μ : Measure (X × Y)} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Countable X] [Countable Y]
    {ν : Measure Y} {κ : Kernel X Y} [IsMarkovKernel κ] {C a : ℝ}
    (hjointLaw : μ.fst ⊗ₘ κ = μ)
    (hfutures : ∀ᵐ x ∂μ.fst, MeasurePowerBound (κ x) ν C a)
    (hroot : MeasurePowerBound ν μ.snd C a)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (hfst : Summable fun x => Real.negMulLog (μ.fst.real {x}))
    (hsnd : Summable fun y => Real.negMulLog (μ.snd.real {y}))
    (hjoint : Summable fun z => Real.negMulLog (μ.real {z})) :
    discreteMeasureEntropy μ.fst + discreteMeasureEntropy μ.snd - discreteMeasureEntropy μ ≤
      (C * C ^ a) ^ (1 / (1-a*a)) / ((a*a) / (1-a*a)) + 1 := by
  have haa : 0 < a*a := mul_pos ha ha
  have haa' : a*a < 1 := (mul_le_of_le_one_right ha.le ha'.le).trans_lt ha'
  have hconst : 0 ≤ C * C ^ a := mul_nonneg hC (Real.rpow_nonneg hC _)
  have hrows : ∀ᵐ x ∂μ.fst, MeasurePowerBound (κ x) μ.snd (C * C ^ a) (a*a) := by
    filter_upwards [hfutures] with x hx
    exact hx.trans hroot hC hC ha.le
  have hpair := MeasurePowerBound.compProd_prod hrows hconst haa.le haa'.le
  rw [hjointLaw] at hpair
  exact (hpair.entropy_defect hconst haa haa' hfst hsnd hjoint).2.2

end ABG5
