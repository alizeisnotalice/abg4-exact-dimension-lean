module

public import ABG5.AddressLaw
public import ABG5.Entropy
public import Harmonic.PointwiseErgodic
public import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace ABG5
open Filter Function MeasureTheory Set
open scoped Topology ENNReal BigOperators

section Maker

variable {X : Type*}

/-- The normalized final `N` terms of an orbit average vanish whenever the
entire orbit average has a finite limit. -/
theorem tendsto_terminal_birkhoff_block (T : X → X) (G : X → ℝ) (x : X) (N : ℕ)
    {d : ℝ} (h : Tendsto (fun n => birkhoffAverage ℝ T G n x) atTop (𝓝 d)) :
    Tendsto (fun n => (∑ j ∈ Finset.range N, G (T^[n - N + j] x)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => ((n - N : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have haux := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_const_nhds (x := (N : ℝ)) |>.div_atTop hcast)
    rw [sub_zero] at haux
    refine haux.congr' ?_
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hN hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    rw [Nat.cast_sub hN, sub_div, div_self hn']
  have hpast := h.comp (tendsto_sub_atTop_nat N) |>.mul hratio
  have hlim := h.sub hpast
  rw [mul_one, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hN
  have hsum : (∑ j ∈ Finset.range n, G (T^[j] x)) =
      (∑ j ∈ Finset.range (n-N), G (T^[j] x)) +
      ∑ j ∈ Finset.range N, G (T^[n-N+j] x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    rw [Finset.sum_range_add]
  rw [Function.comp_apply]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, hsum]
  by_cases h0 : n - N = 0
  · simp [h0]
  · have h0' : ((n - N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp
    ring

private theorem triangular_bound (T : X → X) (f : ℕ → X → ℝ) (g G : X → ℝ)
    (e : X → ℝ) (x : X) {n N : ℕ} (hN : N ≤ n)
    (hdom : ∀ i r : ℕ, |f r (T^[i] x) - g (T^[i] x)| ≤ G (T^[i] x))
    (htail : ∀ i r : ℕ, N ≤ r → |f r (T^[i] x) - g (T^[i] x)| ≤ e (T^[i] x))
    (he : ∀ i : ℕ, 0 ≤ e (T^[i] x)) :
    |(∑ j ∈ Finset.range n, f (n-1-j) (T^[j] x)) / (n : ℝ) -
        birkhoffAverage ℝ T g n x| ≤
      birkhoffAverage ℝ T e n x +
        (∑ j ∈ Finset.range N, G (T^[n-N+j] x)) / (n : ℝ) := by
  let d (i : ℕ) := f (n-1-i) (T^[i] x) - g (T^[i] x)
  have hsplit : (∑ i ∈ Finset.range n, |d i|) =
      (∑ i ∈ Finset.range (n-N), |d i|) + ∑ j ∈ Finset.range N, |d (n-N+j)| := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    rw [Finset.sum_range_add]
  have hprefix := Finset.sum_le_sum (s := Finset.range (n-N)) (f := fun i => |d i|)
    (g := fun i => e (T^[i] x)) fun i hi =>
      htail i (n-1-i) (by have := Finset.mem_range.mp hi; omega)
  have hfull := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => e (T^[i] x)) (Finset.range_subset_range.mpr (Nat.sub_le n N))
    (fun i _ _ => he i)
  have hlast := Finset.sum_le_sum (s := Finset.range N) (f := fun i => |d (n-N+i)|)
    (g := fun i => G (T^[n-N+i] x)) fun i _ => hdom (n-N+i) (n-1-(n-N+i))
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  calc
    |∑ i ∈ Finset.range n, d i| ≤ ∑ i ∈ Finset.range n, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [hsplit]
      exact add_le_add (hprefix.trans hfull) hlast

/-- Maker's triangular average theorem from the pointwise ergodic theorem for
integrable observables. A single integrable bound for all
errors suffices, with no uniform convergence assumption. -/
theorem tendsto_maker_average {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (hBirkhoff : ∀ u : X → ℝ, Integrable u μ →
      ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T u n x) atTop (𝓝 (∫ y, u y ∂μ)))
    (f : ℕ → X → ℝ) (g G : X → ℝ) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hglp : Integrable g μ) (hGlp : Integrable G μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |f n x - g x| ≤ G x)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (∑ j ∈ Finset.range n, f (n-1-j) (T^[j] x)) / (n : ℝ))
      atTop (𝓝 (∫ y, g y ∂μ)) := by
  let e (N : ℕ) (x : X) := ⨆ j : ℕ, |f (N+j) x - g x|
  have heMeas (N : ℕ) : Measurable (e N) :=
    Measurable.iSup fun j => continuous_abs.measurable.comp ((hf (N+j)).sub hg)
  have hEnv : ∀ᵐ x ∂μ, ∀ N : ℕ, (0 ≤ e N x ∧ e N x ≤ G x) ∧
      ∀ r : ℕ, N ≤ r → |f r x - g x| ≤ e N x := by
    filter_upwards [ae_all_iff.mpr hdom] with x hx
    intro N
    have hb : BddAbove (Set.range (fun j : ℕ => |f (N+j) x - g x|)) := ⟨G x, by
      rintro _ ⟨j, rfl⟩
      exact hx (N+j)⟩
    have hle (j : ℕ) : |f (N+j) x - g x| ≤ e N x := le_ciSup hb j
    exact ⟨⟨(abs_nonneg _).trans (hle 0), ciSup_le (fun j => hx (N+j))⟩,
      fun r hr => by simpa [Nat.add_sub_of_le hr] using hle (r-N)⟩
  have hBound (N : ℕ) : ∀ᵐ x ∂μ, ‖e N x‖ ≤ G x := by
    filter_upwards [hEnv] with x hx
    rw [Real.norm_of_nonneg (hx N).1.1]
    exact (hx N).1.2
  have heLp (N : ℕ) : Integrable (e N) μ := hGlp.mono' (heMeas N).aestronglyMeasurable (hBound N)
  have heConv : ∀ᵐ x ∂μ, Tendsto (fun N => e N x) atTop (𝓝 0) := by
    filter_upwards [hEnv, hconv] with x hx hfx
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hfx (ε / 2) (by positivity)
    refine ⟨M, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx N).1.1]
    have he : e N x ≤ ε / 2 := ciSup_le fun j => by
      simpa only [Real.dist_eq] using (hM (N+j) (by omega)).le
    exact he.trans_lt (by linarith)
  have hI : Tendsto (fun N => ∫ x, e N x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence G
      (fun N => (heMeas N).aestronglyMeasurable)
      hGlp hBound heConv
  have hEnvOrbit := ae_all_iff.mpr fun i : ℕ => (hT.quasiMeasurePreserving.iterate i).ae hEnv
  have hDomOrbit := ae_all_iff.mpr fun i : ℕ => (hT.quasiMeasurePreserving.iterate i).ae (ae_all_iff.mpr hdom)
  filter_upwards [hBirkhoff g hglp, hBirkhoff G hGlp, ae_all_iff.mpr (fun N => hBirkhoff (e N) (heLp N)),
    hEnvOrbit, hDomOrbit] with x hx hGX hEx hEnvX hDomX
  have hzero : Tendsto (fun n =>
      (∑ j ∈ Finset.range n, f (n-1-j) (T^[j] x)) / (n : ℝ) -
        birkhoffAverage ℝ T g n x) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hI (ε / 2) (by positivity)
    have hInt : ∫ x, e N x ∂μ < ε / 2 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hlim := (hEx N).add (tendsto_terminal_birkhoff_block T G x N hGX)
    rw [add_zero] at hlim
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
    refine ⟨max N M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    apply (triangular_bound T f g G (e N) x ((le_max_left N M).trans hn) hDomX
      (fun i r hr => (hEnvX i N).2 r hr) (fun i => (hEnvX i N).1.1)).trans_lt
    have hh := hM n ((le_max_right N M).trans hn)
    rw [Real.dist_eq] at hh
    linarith [le_abs_self (birkhoffAverage ℝ T (e N) n x +
      (∑ j ∈ Finset.range N, G (T^[n-N+j] x)) / (n : ℝ) - ∫ y, e N y ∂μ)]
  simpa only [sub_add_cancel, zero_add] using hzero.add hx

end Maker

section Information

variable {ι : Type*} [MeasurableSpace ι]

/-- The information in the first `n` letters of the address. -/
noncomputable def addressInformation (μ : Measure (ℕ → ι)) (n : ℕ) (x : ℕ → ι) : ℝ :=
  -Real.log (μ.real (addressCylinder (addressPrefix n x)))

/-- The information of the first letter with the next `n` letters given. -/
noncomputable def addressConditionalInformation (μ : Measure (ℕ → ι)) (n : ℕ) (x : ℕ → ι) : ℝ :=
  addressInformation μ (n + 1) x - addressInformation μ n (addressShift 1 x)

/-- The reverse chain rule for finite-address information. The formula uses
differences of block informations, so the telescoping identity holds everywhere. -/
theorem addressInformation_eq_reverse_sum (μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ]
    (n : ℕ) (x : ℕ → ι) :
    addressInformation μ n x = ∑ j ∈ Finset.range n,
      addressConditionalInformation μ (n-1-j) ((addressShift 1)^[j] x) := by
  induction n generalizing x with
  | zero =>
    have h : addressCylinder (addressPrefix 0 x) = univ := by
      ext y
      simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      funext j
      exact Fin.elim0 j
    simp [addressInformation, h]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsum : (∑ j ∈ Finset.range n,
      addressConditionalInformation μ (n+1-1-(j+1)) ((addressShift 1)^[j+1] x)) =
        addressInformation μ n (addressShift 1 x) := by
      rw [ih]
      apply Finset.sum_congr rfl
      intro j _
      rw [Function.iterate_succ_apply]
      have hj : n+1 - 1 - (j+1) = n - 1 - j := by omega
      rw [hj]
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero,
      id_eq, addressConditionalInformation]
    ring

/-- The finite future consists of coordinates `1,…,n`. -/
def addressFutureBlock (n : ℕ) (x : ℕ → ι) : Fin n → ι :=
  addressPrefix n (addressShift 1 x)

theorem measurable_addressFutureBlock (n : ℕ) :
    Measurable (addressFutureBlock n : (ℕ → ι) → _) :=
  (measurable_addressPrefix n).comp (measurable_addressShift 1)

/-- The increasing filtration of finite futures, with the initial letter
excluded. -/
def addressFutureFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ι)) where
  seq n := MeasurableSpace.comap (addressFutureBlock n) inferInstance
  mono' m n hmn := by
    let r : (Fin n → ι) → Fin m → ι := fun w j => w (Fin.castLE hmn j)
    have hr : Measurable r := measurable_pi_iff.mpr fun j => measurable_pi_apply (Fin.castLE hmn j)
    have he : (addressFutureBlock m : (ℕ → ι) → _) = r ∘ addressFutureBlock n := rfl
    change MeasurableSpace.comap (addressFutureBlock m) inferInstance ≤
      MeasurableSpace.comap (addressFutureBlock n) inferInstance
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr.comap_le
  le' n := (measurable_addressFutureBlock n).comap_le

/-- The indicator of the event that the initial letter equals `a`. -/
noncomputable def firstLetterIndicator (a : ι) (x : ℕ → ι) : ℝ :=
  {y : ℕ → ι | y 0 = a}.indicator (fun _ => 1) x

variable [MeasurableSingletonClass ι]

private theorem measurableSet_firstLetter (a : ι) : MeasurableSet {y : ℕ → ι | y 0 = a} :=
  show MeasurableSet ((fun y : ℕ → ι => y 0) ⁻¹' {a}) from
    (measurable_pi_apply 0) (measurableSet_singleton a)

private theorem condExp_indicator_pos_on {X : Type*} [m₀ : MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (m : MeasurableSpace X) (hm : m ≤ m₀)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    ∀ᵐ x ∂μ, x ∈ A → 0 < μ[A.indicator (fun _ => (1 : ℝ)) | m] x := by
  let g := A.indicator (fun _ => (1 : ℝ))
  let e := μ[g | m]
  let s := {x | e x ≤ 0}
  have hs : MeasurableSet[m] s := measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hsm := hm s hs
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  have hI : (∫ _ in s ∩ A, (1 : ℝ) ∂μ) ≤ 0 := by
    rw [← setIntegral_indicator hA]
    change (∫ x in s, g x ∂μ) ≤ 0
    rw [← setIntegral_condExp hm hg hs]
    exact integral_nonpos_of_ae (ae_restrict_of_forall_mem hsm (fun x hx => hx))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hI
  have hnull : μ (s ∩ A) = 0 := by
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).not_ge hI
  have hn : ∀ᵐ x ∂μ, x ∉ s ∩ A := by simpa [ae_iff] using hnull
  filter_upwards [hn] with x hx hxA
  exact lt_of_not_ge (fun hx0 => hx ⟨hx0, hxA⟩)

private theorem ae_atom_mass_ne_zero {X Y : Type*} [MeasurableSpace X] [Countable Y]
    (μ : Measure X) (p : X → Y) :
    ∀ᵐ x ∂μ, μ (p ⁻¹' {p x}) ≠ 0 := by
  have h : ∀ w : {w : Y // μ (p ⁻¹' {w}) = 0}, ∀ᵐ x ∂μ, x ∉ p ⁻¹' {w.val} :=
    fun w => ae_iff.mpr (by
      have he : {a | ¬ a ∉ p ⁻¹' {w.val}} = p ⁻¹' {w.val} := by
        ext a
        exact not_not
      rw [he]
      exact w.property)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hzero
  exact hx ⟨p x, hzero⟩ rfl

private theorem condExp_indicator_of_countable_observable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsFiniteMeasure μ] {p : X → Y} (hp : Measurable p)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ,
      μ[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap p inferInstance] x =
        μ.real ((p ⁻¹' {p x}) ∩ A) / μ.real (p ⁻¹' {p x}) := by
  have hmass := ae_atom_mass_ne_zero μ p
  let m := MeasurableSpace.comap p inferInstance
  let g := A.indicator (fun _ => (1 : ℝ))
  let e := μ[g | m]
  have he : StronglyMeasurable[m] e := stronglyMeasurable_condExp
  have hf : e.FactorsThrough p := he.factorsThrough
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  filter_upwards [hmass] with x hx
  let B := p ⁻¹' {p x}
  have hB : MeasurableSet[m] B := ⟨{p x}, measurableSet_singleton _, rfl⟩
  have hint : e x * μ.real B = μ.real (B ∩ A) := by
    calc
      _ = ∫ _ in B, e x ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ y in B, e y ∂μ := (setIntegral_congr_fun (hp.comap_le B hB)
        (fun _ hy => hf hy)).symm
      _ = ∫ y in B, g y ∂μ := setIntegral_condExp hp.comap_le hg hB
      _ = μ.real (B ∩ A) := by
        change (∫ y in B, A.indicator (fun _ => (1 : ℝ)) y ∂μ) = _
        rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  exact (eq_div_iff (ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top _ _⟩)).mpr hint

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem firstLetter_future_inter_eq_cylinder (n : ℕ) (x : ℕ → ι) :
    (addressFutureBlock n ⁻¹' {addressFutureBlock n x}) ∩ {y | y 0 = x 0} =
      addressCylinder (addressPrefix (n+1) x) := by
  ext y
  change (addressFutureBlock n y = addressFutureBlock n x ∧ y 0 = x 0) ↔
    addressPrefix (n+1) y = addressPrefix (n+1) x
  constructor
  · rintro ⟨hF, h0⟩
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    simpa [addressFutureBlock, addressPrefix, addressShift, Nat.add_comm] using congrFun hF j
  · intro h
    refine ⟨funext (fun j => ?_), congrFun h 0⟩
    simpa [addressFutureBlock, addressPrefix, addressShift, Nat.add_comm] using congrFun h j.succ

variable [Countable ι]

theorem measurable_addressInformation (μ : Measure (ℕ → ι)) (n : ℕ) :
    Measurable (addressInformation μ n) :=
  (measurable_of_countable (fun w : Fin n → ι => -Real.log (μ.real (addressCylinder w)))).comp
    (measurable_addressPrefix n)

theorem measurable_addressConditionalInformation (μ : Measure (ℕ → ι)) (n : ℕ) :
    Measurable (addressConditionalInformation μ n) :=
  (measurable_addressInformation μ (n+1)).sub
    ((measurable_addressInformation μ n).comp (measurable_addressShift 1))

/-- Under stationarity the reverse information increment is the negative
logarithm of the conditional probability of the observed initial letter. -/
theorem addressConditionalInformation_eq_log_condExp (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ)
    (n : ℕ) :
    ∀ᵐ x ∂μ, addressConditionalInformation μ n x =
      -Real.log (μ[firstLetterIndicator (x 0) | addressFutureFiltration n] x) := by
  have hprob (a : ι) := condExp_indicator_of_countable_observable μ
    (measurable_addressFutureBlock n) (measurableSet_firstLetter a)
  filter_upwards [ae_all_iff.mpr hprob, ae_atom_mass_ne_zero μ (addressPrefix (n+1)),
    hstat.quasiMeasurePreserving.ae (ae_atom_mass_ne_zero μ (addressPrefix n))] with x hx hxN hxS
  have hEq := hx (x 0)
  change μ[firstLetterIndicator (x 0) | addressFutureFiltration n] x =
    μ.real ((addressFutureBlock n ⁻¹' {addressFutureBlock n x}) ∩ {y | y 0 = x 0}) /
      μ.real (addressFutureBlock n ⁻¹' {addressFutureBlock n x}) at hEq
  rw [firstLetter_future_inter_eq_cylinder n x] at hEq
  have hf : (addressFutureBlock n ⁻¹' {addressFutureBlock n x}) =
      addressShift 1 ⁻¹' addressCylinder (addressPrefix n (addressShift 1 x)) := rfl
  rw [hf, ← map_measureReal_apply hstat.measurable
    ((addressFiltration (ι := ι)).le n _ (measurableSet_addressCylinder _)), hstat.map_eq] at hEq
  have hN : μ.real (addressCylinder (addressPrefix (n+1) x)) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hxN, measure_ne_top _ _⟩
  have hS : μ.real (addressCylinder (addressPrefix n (addressShift 1 x))) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hxS, measure_ne_top _ _⟩
  rw [hEq, Real.log_div hN hS]
  simp only [addressConditionalInformation, addressInformation]
  ring

/-- Limiting information of the first letter conditioned on the entire future. -/
noncomputable def addressInfiniteConditionalInformation (μ : Measure (ℕ → ι)) (x : ℕ → ι) : ℝ :=
  -Real.log (μ[firstLetterIndicator (x 0) | ⨆ n, addressFutureFiltration n] x)

theorem measurable_addressInfiniteConditionalInformation (μ : Measure (ℕ → ι)) :
    Measurable (addressInfiniteConditionalInformation μ) := by
  have hle : (⨆ n, addressFutureFiltration n) ≤
      (inferInstance : MeasurableSpace (ℕ → ι)) := iSup_le fun n => addressFutureFiltration.le n
  have hm (a : ι) : Measurable (μ[firstLetterIndicator a | ⨆ n, addressFutureFiltration n]) :=
    (stronglyMeasurable_condExp.mono hle).measurable
  have h : Measurable fun x : ℕ → ι => μ[firstLetterIndicator (x 0) | ⨆ n, addressFutureFiltration n] x :=
    fun s hs => by
      have heq :
          (fun x : ℕ → ι => μ[firstLetterIndicator (x 0) | ⨆ n, addressFutureFiltration n] x) ⁻¹' s =
            ⋃ a : ι, {y : ℕ → ι | y 0 = a} ∩
              (μ[firstLetterIndicator a | ⨆ n, addressFutureFiltration n]) ⁻¹' s := by
        ext x
        constructor
        · exact fun hx => mem_iUnion.mpr ⟨x 0, rfl, hx⟩
        · intro hx
          obtain ⟨a, ha, hx⟩ := mem_iUnion.mp hx
          have he : x 0 = a := ha
          simpa only [mem_preimage, he] using hx
      rw [heq]
      exact MeasurableSet.iUnion fun a => (measurableSet_firstLetter a).inter (hm a hs)
  exact (Real.measurable_log.comp h).neg

/-- Lévy's upward theorem gives almost sure convergence of the reverse information
increments. Positivity for the realized letter justifies passing through the logarithm. -/
theorem tendsto_addressConditionalInformation (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => addressConditionalInformation μ n x) atTop
      (𝓝 (addressInfiniteConditionalInformation μ x)) := by
  let F := addressFutureFiltration (ι := ι)
  have hle : (⨆ n, F n) ≤ (inferInstance : MeasurableSpace (ℕ → ι)) :=
    iSup_le fun n => F.le n
  have hpos (a : ι) : ∀ᵐ x ∂μ, x 0 = a →
      0 < μ[firstLetterIndicator a | ⨆ n, F n] x :=
    condExp_indicator_pos_on μ _ hle (A := {y | y 0 = a}) (measurableSet_firstLetter a)
  have ht (a : ι) : ∀ᵐ x ∂μ, Tendsto (fun n => μ[firstLetterIndicator a | F n] x) atTop
      (𝓝 (μ[firstLetterIndicator a | ⨆ n, F n] x)) := tendsto_ae_condExp _
  filter_upwards [ae_all_iff.mpr hpos, ae_all_iff.mpr ht,
    ae_all_iff.mpr (addressConditionalInformation_eq_log_condExp μ hstat)] with x hx htx heq
  exact ((htx (x 0)).log (hx (x 0) rfl).ne').neg.congr (fun n => (heq n).symm)

/-- The pointwise cylinder-information limit with an integrable error envelope. -/
theorem tendsto_addressInformation_of_integrable_envelope (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (herg : Ergodic (addressShift 1) μ)
    (hlim : Integrable (addressInfiniteConditionalInformation μ) μ)
    (G : (ℕ → ι) → ℝ) (hG : Integrable G μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ,
      |addressConditionalInformation μ n x - addressInfiniteConditionalInformation μ x| ≤ G x) :
    ∀ᵐ x ∂μ, Tendsto (fun n => addressInformation μ n x / (n : ℝ)) atTop
      (𝓝 (∫ y, addressInfiniteConditionalInformation μ y ∂μ)) := by
  have hBirkhoff (u : (ℕ → ι) → ℝ) (hu : Integrable u μ) :=
    Harmonic.ae_tendsto_birkhoffAverage_integral herg hu
  filter_upwards [tendsto_maker_average μ (addressShift 1) herg.toMeasurePreserving hBirkhoff
    (addressConditionalInformation μ) (addressInfiniteConditionalInformation μ) G
    (measurable_addressConditionalInformation μ) (measurable_addressInfiniteConditionalInformation μ)
    hlim hG hdom
    (tendsto_addressConditionalInformation μ herg.toMeasurePreserving)] with x hx
  simpa only [addressInformation_eq_reverse_sum] using hx

/-- For the conditional probabilities of a fixed event along an increasing
filtration, the event occurs while some conditional probability is below
`δ` with probability at most `δ`. -/
theorem measure_inter_exists_condExp_lt {X : Type*} [m : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    {A : Set X} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ ({x | ∃ n : ℕ, μ[A.indicator (fun _ => (1 : ℝ)) | F n] x < δ} ∩ A) ≤
      ENNReal.ofReal δ := by
  classical
  let g := A.indicator (fun _ => (1 : ℝ))
  let C (n : ℕ) := {x | μ[g | F n] x < δ}
  let E (n : ℕ) := C n \ ⋃ i ∈ Finset.range n, C i
  have hC (n : ℕ) : MeasurableSet[F n] (C n) :=
    measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const
  have hE (n : ℕ) : MeasurableSet[F n] (E n) := (hC n).diff
    (MeasurableSet.biUnion (Finset.range n).finite_toSet.countable fun i hi =>
      F.mono (Nat.le_of_lt (Finset.mem_range.mp hi)) _ (hC i))
  have hcover : {x | ∃ n : ℕ, μ[g | F n] x < δ} = ⋃ n, E n := by
    ext x
    constructor
    · intro hx
      have hex : ∃ n, x ∈ C n := hx
      exact mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hprev => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hprev
        exact (Nat.find_min hex (Finset.mem_range.mp hi)) hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact ⟨i, hxi.1⟩
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hy.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr h, hx.1⟩)
    · exact hx.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr h, hy.1⟩)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  have hmass (n : ℕ) : μ (E n ∩ A) ≤ ENNReal.ofReal δ * μ (E n) := by
    have hEq : μ.real (E n ∩ A) = ∫ x in E n, μ[g | F n] x ∂μ := by
      rw [setIntegral_condExp (F.le n) hg (hE n)]
      change _ = ∫ x in E n, A.indicator (fun _ => (1 : ℝ)) x ∂μ
      rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    have hle : μ.real (E n ∩ A) ≤ δ * μ.real (E n) := by
      rw [hEq, mul_comm δ, ← smul_eq_mul, ← setIntegral_const]
      refine integral_mono_ae integrable_condExp.integrableOn (integrable_const δ) ?_
      exact ae_restrict_of_forall_mem (F.le n _ (hE n)) fun x hx => hx.1.le
    have he := ENNReal.ofReal_le_ofReal hle
    rwa [ofReal_measureReal, ENNReal.ofReal_mul hδ, ofReal_measureReal] at he
  change μ ({x | ∃ n : ℕ, μ[g | F n] x < δ} ∩ A) ≤ ENNReal.ofReal δ
  rw [hcover, iUnion_inter]
  calc
    _ ≤ ∑' n, μ (E n ∩ A) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal δ * μ (E n) := tsum_le_tsum hmass
    _ = ENNReal.ofReal δ * μ (⋃ n, E n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hdisj (fun n => F.le n _ (hE n))]
    _ ≤ ENNReal.ofReal δ * 1 := by
      gcongr
      exact prob_le_one
    _ = _ := mul_one _

/-- The maximal reverse conditional information has a marginal-controlled
exponential threshold bound. -/
theorem measure_exists_addressConditionalInformation_gt
    (μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ]
    (hstat : MeasurePreserving (addressShift 1) μ μ) (t : ℝ) :
    μ {x | ∃ n : ℕ, t < addressConditionalInformation μ n x} ≤
      ∑' a : ι, min (μ {x | x 0 = a}) (ENNReal.ofReal (Real.exp (-t))) := by
  let F := addressFutureFiltration (ι := ι)
  let B (a : ι) := {x | ∃ n : ℕ, μ[firstLetterIndicator a | F n] x < Real.exp (-t)} ∩
    {x | x 0 = a}
  have hp (a : ι) (n : ℕ) : ∀ᵐ x ∂μ, x 0 = a → 0 < μ[firstLetterIndicator a | F n] x :=
    condExp_indicator_pos_on μ _ (F.le n) (A := {y | y 0 = a}) (measurableSet_firstLetter a)
  have hIncl : {x | ∃ n : ℕ, t < addressConditionalInformation μ n x} ≤ᵐ[μ] ⋃ a, B a := by
    filter_upwards [ae_all_iff.mpr (addressConditionalInformation_eq_log_condExp μ hstat),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (hp a))] with x hx hpx
    intro h
    obtain ⟨n, hn⟩ := h
    rw [hx n] at hn
    have hpos := hpx (x 0) n rfl
    have hLog : Real.log (μ[firstLetterIndicator (x 0) | F n] x) < -t := by linarith
    exact mem_iUnion.mpr ⟨x 0, ⟨n, (Real.log_lt_iff_lt_exp hpos).mp hLog⟩, rfl⟩
  refine (measure_mono_ae hIncl).trans ((measure_iUnion_le B).trans ?_)
  apply tsum_le_tsum
  intro a
  exact le_min (measure_mono inter_subset_right)
    (measure_inter_exists_condExp_lt μ F (measurableSet_firstLetter a) (Real.exp_nonneg _))

private theorem le_tsum_nat_thresholds (z : ℝ≥0∞) :
    z ≤ ∑' j : ℕ, if (j : ℝ≥0∞) < z then (1 : ℝ≥0∞) else 0 := by
  classical
  let f (j : ℕ) := if (j : ℝ≥0∞) < z then (1 : ℝ≥0∞) else 0
  let v := ∑' j, f j
  by_contra! hz
  change v < z at hz
  have hv : v ≠ ∞ := (hz.trans_le le_top).ne
  let n := ⌊v.toReal⌋₊ + 1
  have hn : v < (n : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hv (by simp)).mp
    rw [ENNReal.toReal_natCast]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one v.toReal
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) : f j = 1 := by
    have hjn : j ≤ ⌊v.toReal⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hR : (j : ℝ) ≤ v.toReal :=
      (Nat.cast_le.mpr hjn).trans (Nat.floor_le ENNReal.toReal_nonneg)
    have hE : (j : ℝ≥0∞) ≤ v := (ENNReal.toReal_le_toReal (by simp) hv).mp (by simpa using hR)
    exact ite_eq_left (hE.trans_lt hz)
  have hsum : (∑ j ∈ Finset.range n, f j) = (n : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl hterm]
    simp
  exact hn.not_ge (hsum ▸ sum_le_tsum (f := f) (Finset.range n))

/-- The marginal tail condition gives an integrable limiting conditional
information and an integrable envelope for all reverse information errors. -/
theorem addressInformation_integrable_envelope_of_marginal_tail (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ)
    (htail : (∑' j : ℕ, ∑' a : ι, min (μ {x | x 0 = a})
      (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞) :
    Integrable (addressInfiniteConditionalInformation μ) μ ∧
      ∃ G : (ℕ → ι) → ℝ, Integrable G μ ∧
        ∀ n, ∀ᵐ x ∂μ, |addressConditionalInformation μ n x -
          addressInfiniteConditionalInformation μ x| ≤ G x := by
  classical
  let H (x : ℕ → ι) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (addressConditionalInformation μ n x)
  let S (j : ℕ) := {x : ℕ → ι | (j : ℝ≥0∞) < H x}
  have hHm : Measurable H := Measurable.iSup fun n =>
    ENNReal.measurable_ofReal.comp (measurable_addressConditionalInformation μ n)
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_lt measurable_const hHm
  have hS_eq (j : ℕ) : S j = {x | ∃ n : ℕ, (j : ℝ) < addressConditionalInformation μ n x} := by
    ext x
    change (j : ℝ≥0∞) < (⨆ n, ENNReal.ofReal (addressConditionalInformation μ n x)) ↔ _
    rw [lt_iSup_iff, ← ENNReal.ofReal_natCast]
    simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg j), mem_ofPred_eq]
  have hHi : (∫⁻ x, H x ∂μ) < ∞ := by
    calc
      _ ≤ ∫⁻ x, ∑' j : ℕ, (S j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        lintegral_mono fun x => by simpa only [Set.indicator, S, mem_ofPred_eq] using le_tsum_nat_thresholds (H x)
      _ = ∑' j : ℕ, μ (S j) := by
        rw [lintegral_tsum]
        · exact tsum_congr fun j => by rw [lintegral_indicator_const (hS j), one_mul]
        · exact fun j => (measurable_const.indicator (hS j)).aemeasurable
      _ ≤ _ := tsum_le_tsum fun j => by
        rw [hS_eq j]
        exact measure_exists_addressConditionalInformation_gt μ hstat j
      _ < ∞ := htail
  have hG : Integrable (fun x => (H x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHi.ne
  have hleOne (a : ι) (n : ℕ) : ∀ᵐ x ∂μ, μ[firstLetterIndicator a | addressFutureFiltration n] x ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (.of_forall fun x => by
      simp [firstLetterIndicator, indicator_apply]
      split <;> simp)
  have hp (a : ι) (n : ℕ) : ∀ᵐ x ∂μ, x 0 = a →
      0 < μ[firstLetterIndicator a | addressFutureFiltration n] x :=
    condExp_indicator_pos_on μ _ (addressFutureFiltration.le n) (A := {y | y 0 = a})
      (measurableSet_firstLetter a)
  have hbound : ∀ᵐ x ∂μ, ∀ n, 0 ≤ addressConditionalInformation μ n x ∧
      addressConditionalInformation μ n x ≤ (H x).toReal := by
    filter_upwards [ae_lt_top hHm hHi.ne,
      ae_all_iff.mpr (addressConditionalInformation_eq_log_condExp μ hstat),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (hleOne a)),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (hp a))] with x hx hEq hx1 hxp
    intro n
    have hn : 0 ≤ addressConditionalInformation μ n x := by
      rw [hEq n, neg_nonneg]
      exact Real.log_nonpos (hxp (x 0) n rfl).le (hx1 (x 0) n)
    have hle : ENNReal.ofReal (addressConditionalInformation μ n x) ≤ H x :=
      le_iSup (fun n => ENNReal.ofReal (addressConditionalInformation μ n x)) n
    exact ⟨hn, by simpa only [ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono hx.ne hle⟩
  have hconv := tendsto_addressConditionalInformation μ hstat
  have hglim : ∀ᵐ x ∂μ, 0 ≤ addressInfiniteConditionalInformation μ x ∧
      addressInfiniteConditionalInformation μ x ≤ (H x).toReal := by
    filter_upwards [hbound, hconv] with x hx ht
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => (hx n).1),
      le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun n => (hx n).2)⟩
  have hg : Integrable (addressInfiniteConditionalInformation μ) μ :=
    hG.mono' (measurable_addressInfiniteConditionalInformation μ).aestronglyMeasurable (by
      filter_upwards [hglim] with x hx
      simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, |addressConditionalInformation μ n x -
      addressInfiniteConditionalInformation μ x| ≤ (H x).toReal := by
    filter_upwards [hbound, hglim] with x hx hy
    apply abs_le.mpr
    exact ⟨by linarith [(hx n).1, hy.2], by linarith [(hx n).2, hy.1]⟩
  exact ⟨hg, (fun x => (H x).toReal), hG, hdom⟩

/-- A summable marginal tail criterion yields the Shannon–McMillan information
limit on a countable one-sided address space. -/
theorem tendsto_addressInformation_of_marginal_tail (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (herg : Ergodic (addressShift 1) μ)
    (htail : (∑' j : ℕ, ∑' a : ι, min (μ {x | x 0 = a})
      (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => addressInformation μ n x / (n : ℝ)) atTop
      (𝓝 (∫ y, addressInfiniteConditionalInformation μ y ∂μ)) := by
  obtain ⟨hg, G, hG, hdom⟩ :=
    addressInformation_integrable_envelope_of_marginal_tail μ herg.toMeasurePreserving htail
  exact tendsto_addressInformation_of_integrable_envelope μ herg hg G hG hdom

private theorem tsum_min_exp_le (p : ℝ≥0∞) (hp : p ≤ 1) :
    (∑' j : ℕ, min p (ENNReal.ofReal (Real.exp (-(j : ℝ))))) ≤
      ENNReal.ofReal (Real.negMulLog p.toReal) +
        (1 + ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ)))) * p := by
  by_cases h0 : p = 0
  · simp [h0]
  have hpfin : p ≠ ∞ := (hp.trans_lt (by simp)).ne
  have hpR : 0 < p.toReal := ENNReal.toReal_pos h0 hpfin
  have hp1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) hp
  let l := -Real.log p.toReal
  have hl : 0 ≤ l := neg_nonneg.mpr (Real.log_nonpos hpR.le hp1)
  let n := ⌈l⌉₊
  let F (j : ℕ) := min p (ENNReal.ofReal (Real.exp (-(j : ℝ))))
  let e : ℕ ≃ {j : ℕ // j ∉ Finset.range n} :=
    { toFun := fun j => ⟨j + n, by simp⟩
      invFun := fun j => j - n
      left_inv := fun _ => Nat.add_sub_cancel ..
      right_inv := fun j => Subtype.ext (Nat.sub_add_cancel
        (Nat.le_of_not_gt (fun h => j.property (Finset.mem_range.mpr h)))) }
  have hsplit : (∑' j, F j) = (∑ j ∈ Finset.range n, F j) + ∑' j, F (j+n) := by
    rw [← sum_add_tsum_compl (Finset.range n) F]
    exact congrArg (_ + ·) (e.tsum_eq fun j => F j.val).symm
  have hhead : (∑ j ∈ Finset.range n, F j) ≤ (n : ℝ≥0∞) * p := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, p := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp [nsmul_eq_mul]
  have hhead' : (n : ℝ≥0∞) * p ≤ ENNReal.ofReal (Real.negMulLog p.toReal) + p := by
    have h1 : (n : ℝ) ≤ l + 1 := (Nat.ceil_lt_add_one hl).le
    have h₂ : (n : ℝ) * p.toReal ≤ Real.negMulLog p.toReal + p.toReal := by
      calc
        _ ≤ (l+1)*p.toReal := mul_le_mul_of_nonneg_right h1 hpR.le
        _ = _ := by simp [l, Real.negMulLog]; ring
    have h₃ := ENNReal.ofReal_le_ofReal h₂
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hpfin,
      ENNReal.ofReal_add (Real.negMulLog_nonneg hpR.le hp1) hpR.le,
      ENNReal.ofReal_toReal hpfin] at h₃
    exact h₃
  have hbase : ENNReal.ofReal (Real.exp (-(n : ℝ))) ≤ p := by
    have he : Real.exp (-(n : ℝ)) ≤ p.toReal := by
      rw [← Real.exp_log hpR]
      apply Real.exp_le_exp.mpr
      exact neg_le.mpr (Nat.le_ceil l)
    simpa only [ENNReal.ofReal_toReal hpfin] using ENNReal.ofReal_le_ofReal he
  have htail : (∑' j, F (j+n)) ≤ (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ)))) * p := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro j
    calc
      F (j+n) ≤ ENNReal.ofReal (Real.exp (-((j+n : ℕ) : ℝ))) := min_le_right _ _
      _ = ENNReal.ofReal (Real.exp (-(j : ℝ))) *
          ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
        rw [Nat.cast_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ _ := by
        change _ ≤ ENNReal.ofReal (Real.exp (-(j : ℝ))) * p
        gcongr
  rw [hsplit]
  exact (add_le_add (hhead.trans hhead') htail).trans_eq (by
    rw [add_assoc, add_mul, one_mul])

/-- Finite one-letter entropy ensures the marginal tail summability needed for
the countable-alphabet Shannon–McMillan limit. -/
theorem finite_addressInformation_marginal_tail_of_entropy (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ]
    (hentropy : Summable fun a : ι => Real.negMulLog (μ.real {x | x 0 = a})) :
    (∑' j : ℕ, ∑' a : ι, min (μ {x | x 0 = a})
      (ENNReal.ofReal (Real.exp (-(j : ℝ))))) < ∞ := by
  let p (a : ι) := μ {x | x 0 = a}
  have hp (a : ι) : p a ≤ 1 := prob_le_one
  have hHN (a : ι) : 0 ≤ Real.negMulLog (p a).toReal :=
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (by simpa using ENNReal.toReal_mono (by simp) (hp a))
  have hH : (∑' a, ENNReal.ofReal (Real.negMulLog (p a).toReal)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hHN hentropy]
    exact ENNReal.ofReal_lt_top
  have hpSum : (∑' a, p a) = 1 := by
    have hU : (⋃ a : ι, {x | x 0 = a}) = (univ : Set (ℕ → ι)) := by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨x 0, rfl⟩⟩
    have hdisj : Pairwise (Disjoint on fun a : ι => {x : ℕ → ι | x 0 = a}) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun x (hx : x 0 = a) (hy : x 0 = b) => hab (hx.symm.trans hy)
    change (∑' a : ι, μ {x | x 0 = a}) = 1
    rw [← measure_iUnion hdisj measurableSet_firstLetter, hU, measure_univ]
  have hgeo : (∑' j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ)))) < ∞ := by
    have h : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(j : ℝ))) =
        ENNReal.ofReal (Real.exp (-1)) ^ j := by
      intro j
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 2
      ring
    simp_rw [h]
    apply tsum_geometric_lt_top.mpr
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
      ← Real.exp_zero, Real.exp_lt_exp]
    norm_num
  rw [tsum_comm]
  refine (tsum_le_tsum fun a => tsum_min_exp_le (p a) (hp a)).trans_lt ?_
  rw [tsum_add, ENNReal.tsum_mul_left, hpSum, mul_one]
  finiteness

/-- Shannon–McMillan for an ergodic stationary countable address law with
finite entropy of the initial letter. -/
theorem tendsto_addressInformation_of_finite_entropy (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (herg : Ergodic (addressShift 1) μ)
    (hentropy : Summable fun a : ι => Real.negMulLog (μ.real {x | x 0 = a})) :
    ∀ᵐ x ∂μ, Tendsto (fun n => addressInformation μ n x / (n : ℝ)) atTop
      (𝓝 (∫ y, addressInfiniteConditionalInformation μ y ∂μ)) :=
  tendsto_addressInformation_of_marginal_tail μ herg
    (finite_addressInformation_marginal_tail_of_entropy μ hentropy)

/-- The ordinary discrete Shannon entropy of the distribution of an address
prefix, in natural logarithm units. -/
noncomputable def addressBlockEntropy (μ : Measure (ℕ → ι)) (n : ℕ) : ℝ :=
  ∑' w : Fin n → ι, Real.negMulLog (μ.real (addressCylinder w))

theorem integral_addressInformation_eq_blockEntropy (μ : Measure (ℕ → ι)) (n : ℕ)
    (hint : Integrable (addressInformation μ n) μ) :
    (∫ x, addressInformation μ n x ∂μ) = addressBlockEntropy μ n := by
  let p := addressPrefix (ι := ι) n
  let f (w : Fin n → ι) := -Real.log (μ.real (addressCylinder w))
  have hp : Measurable p := measurable_addressPrefix n
  have hf : Measurable f := measurable_of_countable f
  have hfi : Integrable f (μ.map p) :=
    (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mpr hint
  change (∫ x, f (p x) ∂μ) = _
  rw [← integral_map hp.aemeasurable hf.aestronglyMeasurable, integral_countable hfi]
  apply tsum_congr
  intro w
  rw [map_measureReal_apply hp (measurableSet_singleton w), smul_eq_mul]
  change μ.real (addressCylinder w) * -Real.log (μ.real (addressCylinder w)) = _
  simp [Real.negMulLog, neg_mul, mul_neg]

/-- The Shannon–McMillan limit agrees with the limit of the normalized
ordinary block entropies. -/
theorem tendsto_addressBlockEntropy_of_finite_entropy (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] (hstat : MeasurePreserving (addressShift 1) μ μ)
    (hentropy : Summable fun a : ι => Real.negMulLog (μ.real {x | x 0 = a})) :
    Tendsto (fun n => addressBlockEntropy μ n / (n : ℝ)) atTop
      (𝓝 (∫ y, addressInfiniteConditionalInformation μ y ∂μ)) := by
  obtain ⟨hg, G, hG, hdom⟩ := addressInformation_integrable_envelope_of_marginal_tail μ hstat
    (finite_addressInformation_marginal_tail_of_entropy μ hentropy)
  let f := addressConditionalInformation μ
  let g := addressInfiniteConditionalInformation μ
  let T := addressShift (ι := ι) 1
  have hf (j : ℕ) : Integrable (f j) μ := by
    have hi : Integrable (fun x => f j x - g x) μ :=
      hG.mono' (((measurable_addressConditionalInformation μ j).sub
        (measurable_addressInfiniteConditionalInformation μ)).aestronglyMeasurable)
        (by simpa only [Real.norm_eq_abs] using hdom j)
    exact (hi.add hg).congr (.of_forall fun x => show f j x - g x + g x = f j x from sub_add_cancel _ _)
  have hGt : Integrable (fun x => G x + |g x|) μ := hG.add hg.abs
  have hBound (j : ℕ) : ∀ᵐ x ∂μ, ‖f j x‖ ≤ G x + |g x| := by
    filter_upwards [hdom j] with x hx
    rw [Real.norm_eq_abs, ← sub_add_cancel (f j x) (g x)]
    exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
  have hlim : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun j => (hf j).aestronglyMeasurable)
      hGt hBound (tendsto_addressConditionalInformation μ hstat)
  refine hlim.cesaro.congr fun n => ?_
  have hcomp (j : ℕ) : Integrable (fun x => f (n-1-j) (T^[j] x)) μ :=
    (hstat.iterate j).integrable_comp_of_integrable (hf (n-1-j))
  have hsum : Integrable (addressInformation μ n) μ := by
    exact (integrable_finsetSum (Finset.range n) (fun j _ => hcomp j)).congr
      (.of_forall fun x => (addressInformation_eq_reverse_sum μ n x).symm)
  rw [← integral_addressInformation_eq_blockEntropy μ n hsum, inv_mul_eq_div]
  congr 1
  simp_rw [addressInformation_eq_reverse_sum μ n]
  rw [integral_finsetSum (Finset.range n) (fun j _ => hcomp j)]
  have he (j : ℕ) : (∫ x, f (n-1-j) (T^[j] x) ∂μ) = ∫ x, f (n-1-j) x ∂μ := by
    have hh := integral_map (hstat.iterate j).aemeasurable
      (measurable_addressConditionalInformation μ (n-1-j)).aestronglyMeasurable
    rw [(hstat.iterate j).map_eq] at hh
    exact hh.symm
  simp_rw [he]
  exact (Finset.sum_range_reflect (fun j => ∫ x, f j x ∂μ) n).symm

end Information

end ABG5
