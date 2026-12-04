module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace ABG4

open Filter MeasureTheory Set
open scoped ENNReal

/-- The actual probability law conditioned on a positive-mass prefix fiber. -/
noncomputable def normalizedPrefixMeasure {Ω A : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (prefixObs : Ω → A) (a : A) : Measure Ω :=
  (μ (prefixObs ⁻¹' {a}))⁻¹ • μ.restrict (prefixObs ⁻¹' {a})

theorem normalizedPrefixMeasure_isProbabilityMeasure {Ω A : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {prefixObs : Ω → A} {a : A}
    (hpos : μ (prefixObs ⁻¹' {a}) ≠ 0) :
    IsProbabilityMeasure (normalizedPrefixMeasure μ prefixObs a) := by
  constructor
  rw [normalizedPrefixMeasure, smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hpos (measure_ne_top μ _)]

/-- Conditional expectation under the sigma-algebra of a prefix observable
equals integration against the actual normalized restriction on each
positive-mass prefix fiber. -/
theorem condExp_eq_normalizedPrefixIntegral {Ω A : Type*}
    [m : MeasurableSpace Ω] [mA : MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {prefixObs : Ω → A} (hprefix : Measurable prefixObs)
    {f : Ω → ℝ} (hf : Integrable f μ) {ω : Ω}
    (hpos : μ (prefixObs ⁻¹' {prefixObs ω}) ≠ 0) :
    μ[f | mA.comap prefixObs] ω = ∫ u, f u ∂(normalizedPrefixMeasure μ prefixObs (prefixObs ω)) := by
  let C := prefixObs ⁻¹' {prefixObs ω}
  let m₀ := mA.comap prefixObs
  let g := μ[f | m₀]
  have hm₀ : m₀ ≤ m := hprefix.comap_le
  have hC : MeasurableSet[m₀] C :=
    MeasurableSpace.measurableSet_comap.mpr ⟨{prefixObs ω}, measurableSet_singleton _, rfl⟩
  have hg : Measurable[m₀] g := stronglyMeasurable_condExp.measurable
  have hconst : EqOn g (fun _ => g ω) C := by
    intro u hu
    have heq : prefixObs u = prefixObs ω := hu
    obtain ⟨s, _, hs⟩ := MeasurableSpace.measurableSet_comap.mp
      (hg (measurableSet_singleton (g ω)))
    have hw : ω ∈ prefixObs ⁻¹' s := by rw [hs]; rfl
    have hu' : u ∈ prefixObs ⁻¹' s := by simpa only [mem_preimage, heq] using hw
    have : u ∈ g ⁻¹' {g ω} := hs ▸ hu'
    exact this
  have hmass : μ.real C ≠ 0 := by
    intro hz
    exact hpos ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz)
  have hint : (∫ u in C, f u ∂μ) = μ.real C * g ω := by
    rw [← setIntegral_condExp hm₀ hf hC,
      setIntegral_congr_fun (hm₀ C hC) hconst, setIntegral_const, smul_eq_mul]
  change g ω = ∫ u, f u ∂((μ C)⁻¹ • μ.restrict C)
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def, hint,
    ← mul_assoc, inv_mul_cancel₀ hmass, one_mul]

/-- A countable prefix observable has a positive-mass fiber at almost every
sample. This permits the conditional identity without zero-mass choices. -/
theorem ae_positive_prefix_mass {Ω A : Type*}
    [MeasurableSpace Ω] [Countable A]
    {μ : Measure Ω} {prefixObs : Ω → A} :
    ∀ᵐ ω ∂μ, μ (prefixObs ⁻¹' {prefixObs ω}) ≠ 0 := by
  rw [ae_iff]
  let Z := {a : A | μ (prefixObs ⁻¹' {a}) = 0}
  have hZ : {ω : Ω | ¬ μ (prefixObs ⁻¹' {prefixObs ω}) ≠ 0} =
      ⋃ a : Z, prefixObs ⁻¹' ({a.val} : Set A) := by
    ext ω
    simp only [mem_ofPred_eq, not_not, mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨prefixObs ω, h⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, hω⟩
      exact hω.symm ▸ ha
  rw [hZ]
  exact measure_iUnion_null fun a => a.property

/-- If a block variable depends only on the current prefix and the subsequent
word, the actual conditional expectation is the corresponding function
integrated under the pushed-forward normalized prefix law. -/
theorem ae_condExp_eq_prefixWordIntegral {Ω A W : Type*}
    [m : MeasurableSpace Ω] [mA : MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {μ : Measure Ω} [IsFiniteMeasure μ] {prefixObs : Ω → A} (hprefix : Measurable prefixObs)
    {word : Ω → W} (hword : Measurable word)
    {f : Ω → ℝ} (hf : Integrable f μ) (value : A → W → ℝ)
    (hfactor : ∀ᵐ ω ∂μ, f ω = value (prefixObs ω) (word ω)) :
    μ[f | mA.comap prefixObs] =ᵐ[μ] fun ω =>
      ∫ w, value (prefixObs ω) w ∂((normalizedPrefixMeasure μ prefixObs (prefixObs ω)).map word) := by
  filter_upwards [ae_positive_prefix_mass (μ := μ) (prefixObs := prefixObs)] with ω hω
  rw [condExp_eq_normalizedPrefixIntegral hprefix hf hω]
  rw [integral_map hword.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [normalizedPrefixMeasure, integral_smul_measure, smul_eq_mul]
  congr 1
  apply setIntegral_congr_ae (hprefix (measurableSet_singleton _))
  filter_upwards [hfactor] with u hu huC
  rw [hu, show prefixObs u = prefixObs ω from huC]

/-- Any bound holding for the word mean on every positive-mass prefix
holds almost surely for the corresponding conditional expectation. -/
theorem ae_condExp_of_prefixWordIntegral {Ω A W : Type*}
    [m : MeasurableSpace Ω] [mA : MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {μ : Measure Ω} [IsFiniteMeasure μ] {prefixObs : Ω → A} (hprefix : Measurable prefixObs)
    {word : Ω → W} (hword : Measurable word)
    {f : Ω → ℝ} (hf : Integrable f μ) (value : A → W → ℝ)
    (hfactor : ∀ᵐ ω ∂μ, f ω = value (prefixObs ω) (word ω)) (bound : ℝ → Prop)
    (hmean : ∀ a, μ (prefixObs ⁻¹' {a}) ≠ 0 →
      bound (∫ w, value a w ∂((normalizedPrefixMeasure μ prefixObs a).map word))) :
    ∀ᵐ ω ∂μ, bound (μ[f | mA.comap prefixObs] ω) := by
  filter_upwards [ae_positive_prefix_mass (μ := μ) (prefixObs := prefixObs),
    ae_condExp_eq_prefixWordIntegral hprefix hword hf value hfactor] with ω hpos heq
  exact heq ▸ hmean _ hpos

/-- Uniform conditional second moments of a countable prefix-word law
give the unconditional (L^2) property of the original variable. -/
theorem memLp_of_uniform_prefixWord_secondMoment {Ω A W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {prefixObs : Ω → A} (hprefix : Measurable prefixObs)
    {word : Ω → W} (hword : Measurable word)
    {f : Ω → ℝ} (hf : AEMeasurable f μ) (value : A → W → ℝ)
    (hfactor : ∀ᵐ ω ∂μ, f ω = value (prefixObs ω) (word ω)) {V : ℝ}
    (h : ∀ a, μ (prefixObs ⁻¹' {a}) ≠ 0 →
      MemLp (value a) 2 ((normalizedPrefixMeasure μ prefixObs a).map word) ∧
        (∫ w, (value a w)^2 ∂((normalizedPrefixMeasure μ prefixObs a).map word)) ≤ V) :
    MemLp f 2 μ := by
  let C (a : A) := prefixObs ⁻¹' {a}
  let g (x : Ω) := ENNReal.ofReal ((f x)^2)
  have hC (a : A) : MeasurableSet (C a) := hprefix (measurableSet_singleton a)
  have hdisj : Pairwise fun a b => Disjoint (C a) (C b) := by
    intro a b hab
    apply disjoint_left.mpr
    intro x hxa hxb
    exact hab ((mem_singleton_iff.mp hxa).symm.trans (mem_singleton_iff.mp hxb))
  have hcover : ⋃ a, C a = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨prefixObs x, rfl⟩⟩
  have hCell (a : A) : (∫⁻ x in C a, g x ∂μ) ≤ μ (C a) * ENNReal.ofReal V := by
    by_cases hzero : μ (C a) = 0
    · simp [Measure.restrict_eq_zero.mpr hzero, hzero]
    let P := normalizedPrefixMeasure μ prefixObs a
    obtain ⟨hLp, hv⟩ := h a hzero
    have he : g =ᵐ[P] fun x => ENNReal.ofReal ((value a (word x))^2) := by
      apply Measure.ae_smul_measure
      apply (ae_restrict_iff' (hC a)).mpr
      filter_upwards [hfactor] with x hx hxC
      simp only [g, hx, show prefixObs x = a from hxC]
    have hlin : (∫⁻ x, g x ∂P) ≤ ENNReal.ofReal V := by
      rw [lintegral_congr_ae he, ← lintegral_map
        (measurable_of_countable (fun w => ENNReal.ofReal ((value a w)^2))) hword,
        ← ofReal_integral_eq_lintegral_ofReal hLp.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hv
    calc
      _ = μ (C a) * ∫⁻ x, g x ∂P := by
        rw [show P = (μ (C a))⁻¹ • μ.restrict (C a) by rfl, lintegral_smul_measure,
          smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_mul]
      _ ≤ _ := mul_le_mul_right hlin _
  have hTotal : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal V := by
    calc
      _ = ∫⁻ x in ⋃ a, C a, g x ∂μ := by rw [hcover, Measure.restrict_univ]
      _ = ∑' a, ∫⁻ x in C a, g x ∂μ := lintegral_iUnion hC hdisj _
      _ ≤ ∑' a, μ (C a) * ENNReal.ofReal V := tsum_le_tsum hCell
      _ = _ := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj hC, hcover, measure_univ, one_mul]
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hTotal.trans_lt ENNReal.ofReal_lt_top

end ABG4
