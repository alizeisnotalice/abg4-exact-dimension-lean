module

public import ABG4.MixedHomogeneousCoding
public import ABG4.LocalDimension
public import ABG4.MixedWindowTrapping

@[expose] public section

namespace ABG4.MixedHighLocalDimension

open Filter Harmonic MeasureTheory Metric MixedLongRunTransfer MixedHomogeneousAddress
open MixedHomogeneousCoding OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {t : Ambient 2 → ℝ}

local instance labelMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Label count) := ⊤
local instance labelMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Label count) := ⟨fun _ => trivial⟩
local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

private theorem log_clock_rescale {f : ℕ → ℝ} {d a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 d)) :
    Tendsto (fun v : ℝ => f ⌊a*v⌋₊ / v) atTop (𝓝 (d*a)) := by
  have hIndex : Tendsto (fun v : ℝ => ⌊a*v⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine ((h.comp hIndex).mul (tendsto_nat_floor_mul_div_atTop ha.le)).congr' ?_
  filter_upwards [hIndex.eventually (eventually_ge_atTop 1)] with v hv
  change f ⌊a*v⌋₊ / (⌊a*v⌋₊ : ℝ) * ((⌊a*v⌋₊ : ℝ)/v) = _
  have hn : (⌊a*v⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊a*v⌋₊ ≠ 0)
  field_simp

/-- For zero information rate the outer ball alone bounds the limit. -/
private theorem zero_information_outer_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (z : X) (K : ℕ → Set X) (L : ℕ → ℝ)
    (hSupp : ∀ r > 0, 0 < μ.real (ball z r)) (hMass : ∀ n, 0 < μ.real (K n))
    (hOuter : ∀ᶠ n in atTop, K n ≤ᵐ[μ] ball z (Real.exp (-(L n))))
    {χ : ℝ} (hχ : 0 < χ)
    (hInfo : Tendsto (fun n : ℕ => -Real.log (μ.real (K n))/n) atTop (𝓝 0))
    (hL : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ)) :
    Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 0) := by
  let a := 2/χ
  have ha : 0 < a := div_pos (by norm_num) hχ
  have hIndex : Tendsto (fun v : ℝ => ⌊a*v⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
  let F (v : ℝ) := -Real.log (μ.real (ball z (Real.exp (-v))))
  let I (n : ℕ) := -Real.log (μ.real (K n))
  have hF : Monotone F := by
    intro u v huv
    exact neg_le_neg (Real.log_le_log (hSupp _ (Real.exp_pos _))
      (measureReal_mono (ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg huv)))))
  have hFnon (v : ℝ) : 0 ≤ F v := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos ENNReal.toReal_nonneg
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (show μ (ball z (Real.exp (-v))) ≤ 1 from prob_le_one)
  have hOuter' : ∀ᶠ n in atTop, F (L n) ≤ I n := by
    filter_upwards [hOuter] with n hn
    exact neg_le_neg (Real.log_le_log (hMass n)
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hn)))
  have haχ : χ*a = 2 := by dsimp [a]; field_simp
  have hh := log_clock_rescale ha hL
  rw [haχ] at hh
  have hI := log_clock_rescale (f := I) ha hInfo
  rw [zero_mul] at hI
  have hLim : Tendsto (fun v : ℝ => F v / v) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro l hl
      filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      exact hl.trans_le (div_nonneg (hFnon _) hv.le)
    · intro b hb
      filter_upwards [hh.eventually_const_lt (by norm_num : (1:ℝ)<2), hI.eventually_lt_const hb,
        hIndex.eventually hOuter', eventually_gt_atTop (0:ℝ)] with v hv hbv hov hvp
      have hVL : v < L ⌊a*v⌋₊ := by simpa only [one_mul] using (lt_div_iff₀ hvp).mp hv
      exact (div_le_div_of_nonneg_right ((hF hVL.le).trans hov) hvp.le).trans_lt hbv
  have hEnd := hLim.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine hEnd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [localDimensionQuotient, measureReal_def, F, Function.comp_def,
    Real.exp_log (show 0 < r from hr)]

private theorem prefix_word_rate_ae (B : GeneratorBounds t) (label : Bool) {h χ : ℝ}
    (hRate :
      ∀ᵐ z ∂(homogeneousExperiment B label).law,
        Tendsto (fun k => blockInformation ((homogeneousExperiment B label).wordLaw k) k
          ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 h) ∧
        Tendsto (fun k => PhysicalAddressCode.wordWidth k
          ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 χ)) :
    let p := homogeneousParameter label
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    let μ := physicalRootProbability (mixedGraft B p)
    ∀ᵐ z ∂μ, Tendsto (fun n => -Real.log (μ.real (A.cylinder n z))/n) atTop (𝓝 h) ∧
      Tendsto (fun n => A.clock n z/n) atTop (𝓝 χ) := by
  intro p A μ
  let E := homogeneousExperiment B label
  have hlaw : E.law = μ := homogeneous_seed_law_eq_original B label
  rw [hlaw] at hRate
  have hw (n : ℕ) : E.wordLaw n = μ.map (A.word 0 n) := by
    rw [PhysicalRootWordExperiment.wordLaw, hlaw]
    exact Measure.map_congr (root_seed_word_eq B label n).symm
  filter_upwards [hRate, ae_all_iff.mpr (root_seed_word_eq B label)] with z hz hzWord
  have hcell (n : ℕ) : (A.word 0 n ⁻¹' {A.word 0 n z}) = A.cylinder n z := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, PhysicalAddressCode.cylinder,
      PhysicalAddressCode.word, Nat.zero_add, List.drop_zero, Subtype.ext_iff]
  have hObs (n : ℕ) : (E.wordLaw n).real {E.code.word 0 n z} = μ.real (A.cylinder n z) := by
    rw [← hzWord n, hw n, map_measureReal_apply (A.measurable_word 0 n) (measurableSet_singleton _), hcell]
  have hClock (n : ℕ) : PhysicalAddressCode.wordWidth n (A.word 0 n z) = A.clock n z/n := by
    rw [PhysicalAddressCode.wordWidth, PhysicalAddressCode.clock, ((layout (roundedNodeHeight t) p).site_metrics _).1]
    simp only [PhysicalAddressCode.word, Nat.zero_add, List.drop_zero]
  refine ⟨?_,?_⟩
  · have hInfo := hz.1
    change Tendsto (fun n => -Real.log ((E.wordLaw n).real {E.code.word 0 n z})/n)
      atTop (𝓝 h) at hInfo
    exact hInfo.congr (fun n => by rw [hObs])
  · have hWidth := hz.2
    change Tendsto (fun n => PhysicalAddressCode.wordWidth n (E.code.word 0 n z))
      atTop (𝓝 χ) at hWidth
    exact hWidth.congr (fun n => by
      have hn : A.word 0 n z = E.code.word 0 n z := hzWord n
      rw [← hn, hClock])

/-- The actual root aperture is exact dimensional whenever its genuine
homogeneous seed has the indicated finite-word rates. No strict entropy
surplus is needed, including in the zero-information case. -/
theorem homogeneous_localDimension_of_rates (B : GeneratorBounds t) (label : Bool)
    {h χ : ℝ} (hχ : 0 < χ)
    (hRate :
      ∀ᵐ z ∂(homogeneousExperiment B label).law,
        Tendsto (fun k => blockInformation ((homogeneousExperiment B label).wordLaw k) k
          ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 h) ∧
        Tendsto (fun k => PhysicalAddressCode.wordWidth k
          ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 χ)) :
    let μ := physicalRootProbability (mixedGraft B (homogeneousParameter label))
    0 ≤ h ∧ ∀ᵐ z ∂μ, Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 (h/χ)) := by
  intro μ
  let p := homogeneousParameter label
  let G := geometry B p
  let A := PhysicalAddressCode.ofGeometry G
  let _ : IsProbabilityMeasure μ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B p).1
      (mixedGraft_topology B p).2.2.2.1).ne'
  have hR := prefix_word_rate_ae B label hRate
  have h₀ : 0 ≤ h := by
    obtain ⟨z,hz⟩ := hR.exists
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hz.1
    intro n
    have hm : μ.real (A.cylinder n z) ≤ 1 := by
      simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (show μ (A.cylinder n z) ≤ 1 from prob_le_one)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hm)) (Nat.cast_nonneg _)
  refine ⟨h₀,?_⟩
  filter_upwards [hR,A.ae_positive_cylinder_real μ,mixed_ae_physical_window_trapping B p,
    (show ∀ᵐ z ∂μ, z ∈ μ.support from Measure.support_mem_ae)] with z hz hzMass hTr hs
  let U (n : ℕ) := A.clock n z + √(n:ℝ) + Real.log 12
  let L (n : ℕ) := A.clock n z - Real.log 3
  have hCov := mixed_ae_coded_window B p
  obtain ⟨hInner,hOuter,hU,hL⟩ := hTr
  have hIn : ∀ᶠ n in atTop, ball z (Real.exp (-U n)) ≤ᵐ[μ] A.cylinder n z := by
    filter_upwards [hInner] with n hn
    filter_upwards [hn,A.ae_cylinder_eq_window μ G hCov n z] with x hx hx'
    exact fun h => hx'.mpr (hx h)
  have hOut : ∀ᶠ n in atTop, A.cylinder n z ≤ᵐ[μ] ball z (Real.exp (-L n)) := by
    filter_upwards [hOuter] with n hn
    filter_upwards [hn,A.ae_cylinder_eq_window μ G hCov n z] with x hx hx'
    exact fun h => hx (hx'.mp h)
  have hU' : Tendsto (fun n : ℕ => U n/n) atTop (𝓝 χ) := by
    have hu : Tendsto (fun n : ℕ => U n/n - A.clock n z/n) atTop (𝓝 0) := hU
    have hc : Tendsto (fun n : ℕ => A.clock n z/n) atTop (𝓝 χ) := hz.2
    simpa only [sub_add_cancel, zero_add] using hu.add hc
  have hL' : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 χ) := by
    have hl : Tendsto (fun n : ℕ => L n/n - A.clock n z/n) atTop (𝓝 0) := hL
    have hc : Tendsto (fun n : ℕ => A.clock n z/n) atTop (𝓝 χ) := hz.2
    simpa only [sub_add_cancel, zero_add] using hl.add hc
  have hSupp (r : ℝ) (hr : 0 < r) : 0 < μ.real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).1 hs _ (ball_mem_nhds z hr)).ne'
      (measure_ne_top _ _)
  rcases eq_or_lt_of_le h₀ with h0 | hp
  · rw [← h0,zero_div]
    exact zero_information_outer_ball μ z (fun n => A.cylinder n z) L hSupp hzMass hOut hχ
      (h0.symm ▸ hz.1) hL'
  · exact cylinder_to_ball μ z (fun n => A.cylinder n z) U L hSupp hzMass hIn hOut hp hχ hz.1 hU' hL'

/-- The pure high pinned aperture has local dimension h₁/χ₁ almost
surely, with h₁ and χ₁ from the actual stationary address law. -/
theorem actual_pure_high_localDimension (B : GeneratorBounds t) :
    ∃ ν : Measure (ℕ → Label (Alphabet t)), IsProbabilityMeasure ν ∧
      Ergodic (ABG5.addressShift 1) ν ∧
      ν ≪ seedAddressLaw B true ∧ seedAddressLaw B true ≪ ν ∧
      Integrable (fun x => letterLogWidth (x 0)) ν ∧
      Summable (fun b => Real.negMulLog (ν.real {x | x 0 = b})) ∧
      let h₁ := ∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν
      let χ₁ := ∫ x, letterLogWidth (x 0) ∂ν
      let μ := physicalRootProbability (mixedGraft B 1)
      0 ≤ h₁ ∧ 0 < χ₁ ∧
        ∀ᵐ z ∂μ, Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 (h₁/χ₁)) := by
  obtain ⟨ν,hν,hErg,hFrom,hTo,hWidth,hEntropy,hχ,hRate⟩ :=
    actual_homogeneous_stationary_rates B true
  obtain ⟨h₀,hLocal⟩ := homogeneous_localDimension_of_rates B true hχ hRate
  exact ⟨ν,hν,hErg,hFrom,hTo,hWidth,hEntropy,h₀,hχ,hLocal⟩

end
end ABG4.MixedHighLocalDimension
