module

public import ABG4.PhysicalPrefixLaws

@[expose] public section
namespace ABG4

open Filter Finset Harmonic MeasureTheory OrganizedSites Set
open scoped ENNReal Topology

attribute [local instance] addressMeasurableSpace addressMeasurableSingletonClass
  wordMeasurableSpace wordMeasurableSingletonClass

/-- A power comparison on the word laws bounds rooted cross-information
by an affine function of actual mixed information. -/
theorem blockInformation_secondMoment_of_powerBound {W : Type*}
    [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C α V : ℝ} {k : ℕ} (hk : 0 < k) (hα : 0 < α)
    (power : MeasurePowerBound P Q C α)
    (hm : MemLp (blockInformation P k) 2 P)
    (hV : (∫ w, (blockInformation P k w)^2 ∂P) ≤ V) :
    MemLp (blockInformation Q k) 2 P ∧
      (∫ w, (blockInformation Q k w)^2 ∂P) ≤ 2*(α⁻¹)^2*((Real.log C)^2+V) := by
  have hC : 1 ≤ C := by simpa using power univ MeasurableSet.univ
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  apply information_second_moment hm (measurable_of_countable _).aemeasurable hV
  apply ae_iff_of_countable.mpr
  intro w hw
  have hp : 0 < P.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
  have hq : 0 < Q.real {w} := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro hz
    exact hw ((power.absolutelyContinuous hα) hz)
  have hq₁ : Q.real {w} ≤ 1 := measureReal_le_one
  have hlog := Real.log_le_log hp (power {w} (measurableSet_singleton w))
  rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq] at hlog
  constructor
  · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq.le hq₁)) hk'.le
  · unfold blockInformation
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hα).mpr
    calc
      -Real.log (Q.real {w}) / (k : ℝ) * α =
          (-α * Real.log (Q.real {w})) / (k : ℝ) := by ring
      _ ≤ (Real.log C + -Real.log (P.real {w})) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hk'.le
      _ = Real.log C / (k : ℝ) + -Real.log (P.real {w}) / (k : ℝ) := add_div _ _ _
      _ ≤ _ := add_le_add_left ((div_le_iff₀ hk').2
        (le_mul_of_one_le_right (Real.log_nonneg hC) hk₁)) _

namespace PhysicalWordTransfer.StepMoments

variable {count : ℕ → ℕ} {R : Rules count} {layout : Layout R}
variable {A : PhysicalAddressCode layout} {μ : Measure (Ambient 3)}

/-- Uniform exponential tails in natural log-width and an affine bound on
positive child atoms give both one-generation moments of the actual law. -/
noncomputable def of_childWord_exponentialTail {C b a₀ L : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b)
    (tail : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
      ∀ t > 0, (A.wordLaw μ n 1 a) {w | t < PhysicalAddressCode.wordWidth 1 w} ≤
        ENNReal.ofReal (C * Real.exp (-b*t)))
    (info : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
      ∀ w, 0 < (A.wordLaw μ n 1 a).real {w} →
        -Real.log ((A.wordLaw μ n 1 a).real {w}) ≤ L * (a₀ + PhysicalAddressCode.wordWidth 1 w))
    [IsFiniteMeasure μ] :
    StepMoments (A := A) (μ := μ) := by
  let V := 2*C/b^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hJ (n : ℕ) (a : R.Address) (ha : μ (A.atDepth n ⁻¹' {a}) ≠ 0) :
      MemLp (PhysicalAddressCode.wordWidth 1) 2 (A.wordLaw μ n 1 a) ∧
        (∫ w, (PhysicalAddressCode.wordWidth 1 w)^2 ∂(A.wordLaw μ n 1 a)) ≤ V :=
    second_moment_of_exponential_tail (A.wordLaw μ n 1 a)
      (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun w => by
        unfold PhysicalAddressCode.wordWidth
        positivity) hC hb (tail n a ha)
  refine ⟨max V (2*L^2*(a₀^2+V)), hV.trans (le_max_left _ _), ?_, ?_⟩
  · intro n a ha
    let _ := A.wordLaw_isProbabilityMeasure (k := 1) ha
    have hbound : ∀ᵐ w ∂(A.wordLaw μ n 1 a),
        0 ≤ blockInformation (A.wordLaw μ n 1 a) 1 w ∧
          blockInformation (A.wordLaw μ n 1 a) 1 w ≤ L * (a₀ + PhysicalAddressCode.wordWidth 1 w) := by
      apply ae_iff_of_countable.mpr
      intro w hw
      have hp : 0 < (A.wordLaw μ n 1 a).real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
      have hle : (A.wordLaw μ n 1 a).real {w} ≤ 1 := measureReal_le_one
      simpa only [blockInformation, Nat.cast_one, div_one] using
        ⟨neg_nonneg.mpr (Real.log_nonpos hp.le hle), info n a ha w hp⟩
    obtain ⟨hLp, hmoment⟩ := information_second_moment (hJ n a ha).1
      (measurable_of_countable _).aemeasurable (hJ n a ha).2 hbound
    exact ⟨hLp, hmoment.trans (le_max_right _ _)⟩
  · intro n a ha
    exact ⟨(hJ n a ha).1, (hJ n a ha).2.trans (le_max_left _ _)⟩

end PhysicalWordTransfer.StepMoments

namespace PhysicalAddressCode

variable {count : ℕ → ℕ} {R : Rules count} {layout : Layout R}
variable (A : PhysicalAddressCode layout) {μ : Measure (Ambient 3)} [IsFiniteMeasure μ]

/-- Conditioning a second time on a positive descendant prefix gives its
original conditional law. -/
theorem normalizedPrefixMeasure_descendant {start n : ℕ} (hsn : start ≤ n)
    {a c : R.Address} (ha : μ (A.atDepth start ⁻¹' {a}) ≠ 0)
    (hc : (normalizedPrefixMeasure μ (A.atDepth start) a) (A.atDepth n ⁻¹' {c}) ≠ 0) :
    μ (A.atDepth n ⁻¹' {c}) ≠ 0 ∧
      normalizedPrefixMeasure (normalizedPrefixMeasure μ (A.atDepth start) a) (A.atDepth n) c =
        normalizedPrefixMeasure μ (A.atDepth n) c := by
  let S := A.atDepth start ⁻¹' {a}
  let D := A.atDepth n ⁻¹' {c}
  have hD : MeasurableSet D := A.measurable n (measurableSet_singleton c)
  change ((μ S)⁻¹ • μ.restrict S) D ≠ 0 at hc
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hD] at hc
  have hinter : μ (D ∩ S) ≠ 0 := fun h => hc (by rw [h, mul_zero])
  have hne : (D ∩ S).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hinter
    exact hinter rfl
  obtain ⟨z, hzD, hzS⟩ := hne
  have hsub : D ⊆ S := by
    intro y hy
    have he : A.atDepth n y = A.atDepth n z := hy.trans hzD.symm
    exact (A.earlier_eq_of_atDepth_eq hsn he).trans hzS
  rw [inter_eq_left.mpr hsub] at hinter
  refine ⟨hinter, ?_⟩
  change (((μ S)⁻¹ • μ.restrict S) D)⁻¹ • ((μ S)⁻¹ • μ.restrict S).restrict D =
    (μ D)⁻¹ • μ.restrict D
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub, smul_apply,
    smul_eq_mul, Measure.restrict_apply hD, inter_eq_left.mpr hsub, smul_smul,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hinter), inv_inv, mul_comm (μ S) _, mul_assoc,
    ENNReal.mul_inv_cancel ha (measure_ne_top _ _), mul_one]

private theorem prefixWord_moment_under_prefix {start n : ℕ} (hsn : start ≤ n)
    {a : R.Address} (ha : μ (A.atDepth start ⁻¹' {a}) ≠ 0)
    {Y : Ambient 3 → ℝ} (hY : Measurable Y) (value : R.Address → Word count → ℝ)
    (factor : ∀ᵐ z ∂μ, Y z = value (A.atDepth n z) (A.word n 1 z)) {V : ℝ}
    (h : ∀ c, μ (A.atDepth n ⁻¹' {c}) ≠ 0 →
      MemLp (value c) 2 (A.wordLaw μ n 1 c) ∧
        (∫ w, (value c w)^2 ∂(A.wordLaw μ n 1 c)) ≤ V) :
    let ν := normalizedPrefixMeasure μ (A.atDepth start) a
    MemLp Y 2 ν ∧ (∫ z, (Y z)^2 ∂ν) ≤ V := by
  let ν := normalizedPrefixMeasure μ (A.atDepth start) a
  let _ : IsProbabilityMeasure ν := normalizedPrefixMeasure_isProbabilityMeasure ha
  have hn (c : R.Address) (hc : ν (A.atDepth n ⁻¹' {c}) ≠ 0) :
      MemLp (value c) 2 (A.wordLaw ν n 1 c) ∧
        (∫ w, (value c w)^2 ∂(A.wordLaw ν n 1 c)) ≤ V := by
    obtain ⟨hm, he⟩ := A.normalizedPrefixMeasure_descendant hsn ha hc
    change normalizedPrefixMeasure ν (A.atDepth n) c = _ at he
    simpa only [wordLaw, he] using h c hm
  have hfactor : ∀ᵐ z ∂ν, Y z = value (A.atDepth n z) (A.word n 1 z) :=
    Measure.ae_smul_measure (ae_mono Measure.restrict_le_self factor) _
  have hLp : MemLp Y 2 ν := memLp_of_uniform_prefixWord_secondMoment
    (A.measurable n) (A.measurable_word n 1) hY.aemeasurable value hfactor hn
  refine ⟨hLp, ?_⟩
  let f := fun z => (Y z)^2
  have hle : ∀ᵐ z ∂ν, ν[f | A.filtration n] z ≤ V := by
    refine ae_condExp_of_prefixWordIntegral (A.measurable n) (A.measurable_word n 1)
      hLp.integrable_sq (fun c w => (value c w)^2) ?_ (fun x => x ≤ V) ?_
    · filter_upwards [hfactor] with z hz
      exact congrArg (fun x : ℝ => x^2) hz
    · exact fun c hc => (hn c hc).2
  change (∫ z, f z ∂ν) ≤ V
  rw [← integral_condExp (A.filtration.le n)]
  simpa [integral_const, measureReal_def] using
    integral_mono_ae integrable_condExp (integrable_const V) hle

private theorem blockWord_moment_of_childWord_moments {start k : ℕ} (hk : 0 < k)
    {a : R.Address} (ha : μ (A.atDepth start ⁻¹' {a}) ≠ 0)
    (Y : ℕ → Ambient 3 → ℝ) (hY : ∀ n, Measurable (Y n))
    (value : ℕ → R.Address → Word count → ℝ)
    (factor : ∀ n, ∀ᵐ z ∂μ, Y n z = value n (A.atDepth n z) (A.word n 1 z))
    {V : ℝ} (moments : ∀ n c, μ (A.atDepth n ⁻¹' {c}) ≠ 0 →
      MemLp (value n c) 2 (A.wordLaw μ n 1 c) ∧
        (∫ w, (value n c w)^2 ∂(A.wordLaw μ n 1 c)) ≤ V)
    (average : Word count → ℝ)
    (blockFactor : ∀ᵐ z ∂μ, A.atDepth start z = a →
      (∑ i ∈ range k, Y (start+i) z) / (k : ℝ) = average (A.word start k z)) :
    MemLp average 2 (A.wordLaw μ start k a) ∧
      (∫ w, (average w)^2 ∂(A.wordLaw μ start k a)) ≤ V := by
  let ν := normalizedPrefixMeasure μ (A.atDepth start) a
  have hstep (i : ℕ) : MemLp (Y (start+i)) 2 ν ∧
      (∫ z, (Y (start+i) z)^2 ∂ν) ≤ V :=
    A.prefixWord_moment_under_prefix (Nat.le_add_right start i) ha
      (hY (start+i)) (value (start+i)) (factor (start+i)) (moments (start+i))
  let sum := fun z => ∑ i ∈ range k, Y (start+i) z
  have hsum : MemLp sum 2 ν ∧ (∫ z, (sum z)^2 ∂ν) ≤ (k : ℝ)^2 * V := by
    simpa only [sum, card_range] using block_second_moment (range k) (fun i => Y (start+i))
      (fun i _ => (hstep i).1) (fun i _ => (hstep i).2)
  have hfactor : (fun z => sum z / (k : ℝ)) =ᵐ[ν] average ∘ A.word start k := by
    apply Measure.ae_smul_measure
    apply (ae_restrict_iff' (A.measurable start (measurableSet_singleton a))).mpr
    exact blockFactor
  have hsumLp : MemLp (fun z => sum z / (k : ℝ)) 2 ν := by
    simpa only [div_eq_mul_inv] using hsum.1.mul_const (k : ℝ)⁻¹
  have hm : Measurable average := measurable_of_countable _
  refine ⟨(memLp_map_measure_iff hm.aestronglyMeasurable
    (A.measurable_word start k).aemeasurable).2 ((memLp_congr_ae hfactor).1 hsumLp), ?_⟩
  rw [wordLaw, integral_map (A.measurable_word start k).aemeasurable
    (hm.pow_const 2).aestronglyMeasurable]
  have he : (fun z => (average (A.word start k z))^2) =ᵐ[ν] fun z => (sum z / (k : ℝ))^2 := by
    filter_upwards [hfactor] with z hz
    exact congrArg (fun x : ℝ => x^2) hz.symm
  rw [integral_congr_ae he]
  simp only [div_pow, integral_div]
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hk))).2 (by simpa only [mul_comm] using hsum.2)

/-- The normalized second moments of an actual mixed block follow from
those of its one-step information and contraction. -/
theorem wordLaw_block_moments (M : PhysicalWordTransfer.StepMoments (A := A) (μ := μ))
    {start k : ℕ} (hk : 0 < k) {a : R.Address} (ha : μ (A.atDepth start ⁻¹' {a}) ≠ 0) :
    (MemLp (blockInformation (A.wordLaw μ start k a) k) 2 (A.wordLaw μ start k a) ∧
      (∫ w, (blockInformation (A.wordLaw μ start k a) k w)^2 ∂(A.wordLaw μ start k a)) ≤ M.variance) ∧
    (MemLp (wordWidth k) 2 (A.wordLaw μ start k a) ∧
      (∫ w, (wordWidth k w)^2 ∂(A.wordLaw μ start k a)) ≤ M.variance) := by
  constructor
  · refine A.blockWord_moment_of_childWord_moments hk ha (informationIncrement μ A.cylinder)
      (fun n => ((A.informationIncrement_adapted μ n).mono (A.filtration.le _)).measurable)
      (fun n c => blockInformation (A.wordLaw μ n 1 c) 1) ?_ M.information _ ?_
    · intro n
      filter_upwards [A.ae_scheduleBlock_information_eq_wordInformation μ 1 n] with z hz
      simpa [scheduleBlock] using hz
    · filter_upwards [A.ae_positive_cylinder_real μ] with z hz hza
      subst a
      have ht := conditional_information_sum μ (fun j => A.cylinder (start+j) z)
        (fun j => hz (start+j)) k
      simp only [Nat.add_zero] at ht
      rw [blockInformation, A.wordLaw_observed_atom, conditionalWeight,
        Real.log_div (hz _).ne' (hz _).ne']
      exact congrArg (fun x : ℝ => x / (k : ℝ)) (by
        simp only [informationIncrement, Nat.add_assoc] at ⊢
        rw [ht]
        ring)
  · refine A.blockWord_moment_of_childWord_moments hk ha (clockIncrement A.clock)
      (fun n => ((A.clockIncrement_adapted n).mono (A.filtration.le _)).measurable)
      (fun _ _ => wordWidth 1) ?_ M.contraction _ ?_
    · intro n
      exact Eventually.of_forall fun z => by
        simpa [scheduleBlock] using A.scheduleBlock_clock_eq_wordWidth 1 n z
    · refine Eventually.of_forall fun z _ => ?_
      have ht (j : ℕ) : (∑ i ∈ range j, clockIncrement A.clock (start+i) z) =
          A.clock (start+j) z - A.clock start z := by
        induction j with
        | zero => simp
        | succ j ih => rw [sum_range_succ, ih, clockIncrement, Nat.add_assoc]; ring
      rw [ht, A.clock_difference, wordWidth]

/-- The upper power comparison to a reference word law supplies the
cross-information second moment used in the physical block transfer. -/
theorem wordLaw_rooted_block_moments
    (M : PhysicalWordTransfer.StepMoments (A := A) (μ := μ))
    {start k : ℕ} (hk : 0 < k) {a : R.Address} (ha : μ (A.atDepth start ⁻¹' {a}) ≠ 0)
    {Q : Measure (Word count)} [IsProbabilityMeasure Q]
    {C α : ℝ} (hα : 0 < α) (power : MeasurePowerBound (A.wordLaw μ start k a) Q C α) :
    (MemLp (blockInformation Q k) 2 (A.wordLaw μ start k a) ∧
      (∫ w, (blockInformation Q k w)^2 ∂(A.wordLaw μ start k a)) ≤
        2*(α⁻¹)^2*((Real.log C)^2+M.variance)) ∧
    (MemLp (wordWidth k) 2 (A.wordLaw μ start k a) ∧
      (∫ w, (wordWidth k w)^2 ∂(A.wordLaw μ start k a)) ≤ M.variance) := by
  let _ := A.wordLaw_isProbabilityMeasure (k := k) ha
  obtain ⟨hI, hJ⟩ := A.wordLaw_block_moments M hk ha
  exact ⟨blockInformation_secondMoment_of_powerBound hk hα power hI.1 hI.2, hJ⟩

end PhysicalAddressCode

namespace PhysicalWordTransfer

open PhysicalStage

variable {count : ℕ → ℕ} {R : Rules count} {layout : Layout R}
variable {A : PhysicalAddressCode layout} {μ : Measure (Ambient 3)} [IsFiniteMeasure μ]
variable {p : ℝ} {positive : CapProfile} {hRate χRate : Bool → ℝ}

/-- Construct the physical block-transfer input using only one-generation
moments and the upper power comparison for the actual word laws. -/
noncomputable def of_stepMoments (M : StepMoments (A := A) (μ := μ))
    (seeds : ∀ label, PhysicalRootWordExperiment count (fun _ => seedProfile positive label))
    (suffixes : ∀ start, PhysicalRootWordExperiment count (fun n => profileAt p positive (start + n)))
    (homogeneous : ∀ label, ∀ᵐ z ∂(seeds label).law,
      Tendsto (fun k => blockInformation ((seeds label).wordLaw k) k
        ((seeds label).code.word 0 k z)) atTop (𝓝 (hRate label)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k ((seeds label).code.word 0 k z))
        atTop (𝓝 (χRate label)))
    (geometry : PhysicalLongRunGeometry seeds suffixes)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hα₁ : α < 1)
    (power : ∀ k start a, μ (A.atDepth start ⁻¹' {a}) ≠ 0 →
      MeasurePowerBound (A.wordLaw μ start k a) ((suffixes start).wordLaw k) C α) :
    PhysicalWordTransfer A μ p positive hRate χRate := by
  let V := max M.variance (2*(α⁻¹)^2*((Real.log C)^2+M.variance))
  have hV : 0 ≤ V := M.nonnegative.trans (le_max_left _ _)
  refine ⟨seeds, suffixes, homogeneous, geometry, C, α, V, hC, hα, hα₁, power, ?_, ?_⟩
  · intro k start a ha
    by_cases hk : k = 0
    · subst k
      have hz : blockInformation ((suffixes start).wordLaw 0) 0 = 0 := by
        funext w
        simp [blockInformation]
      rw [hz]
      exact ⟨MemLp.zero, by simpa using hV⟩
    · obtain ⟨hLp, hmoment⟩ :=
        (A.wordLaw_rooted_block_moments M (Nat.pos_of_ne_zero hk) ha hα (power k start a ha)).1
      exact ⟨hLp, hmoment.trans (le_max_right _ _)⟩
  · intro k start a ha
    by_cases hk : k = 0
    · subst k
      have hz : PhysicalAddressCode.wordWidth (count := count) 0 = 0 := by
        funext w
        simp [PhysicalAddressCode.wordWidth]
      rw [hz]
      exact ⟨MemLp.zero, by simpa using hV⟩
    · obtain ⟨hLp, hmoment⟩ := (A.wordLaw_block_moments M (Nat.pos_of_ne_zero hk) ha).2
      exact ⟨hLp, hmoment.trans (le_max_left _ _)⟩

end PhysicalWordTransfer
end ABG4
