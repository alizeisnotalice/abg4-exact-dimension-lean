module

public import ABG4.MixedHomogeneousAperture
public import ABG4.MixedHomogeneousAddress

@[expose] public section

namespace ABG4.MixedHomogeneousCoding

open Filter Harmonic MeasureTheory Metric MixedLongRunTransfer MixedPrefixGeometry
open MixedHomogeneousAperture MixedHomogeneousAddress
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 3072
set_option maxHeartbeats 1400000

variable {t : Ambient 2 → ℝ}

local instance labelMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Label count) := ⊤
local instance labelMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Label count) := ⟨fun _ => trivial⟩
local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩
local instance addressMeasurableSpace {count : ℕ → ℕ} (R : Rules count) : MeasurableSpace R.Address := ⊤
local instance addressMeasurableSingletonClass {count : ℕ → ℕ} (R : Rules count) :
    MeasurableSingletonClass R.Address := ⟨fun _ => trivial⟩

abbrev P (label : Bool) := homogeneousParameter label
private abbrev R (t : Ambient 2 → ℝ) (label : Bool) := rules (roundedNodeHeight t) (P label)
private abbrev L (t : Ambient 2 → ℝ) (label : Bool) := layout (roundedNodeHeight t) (P label)
abbrev A (B : GeneratorBounds t) (label : Bool) :=
  PhysicalAddressCode.ofGeometry (geometry B (P label))
abbrev μ (B : GeneratorBounds t) (label : Bool) :=
  physicalRootProbability (mixedGraft B (P label))

private theorem probability_of_same_root {G U : Set (Ambient 3)}
    (he : horizontalRoot G = horizontalRoot U) :
    physicalRootProbability G = physicalRootProbability U := by
  change normalizedHorizontalRootMeasure G = normalizedHorizontalRootMeasure U
  unfold normalizedHorizontalRootMeasure
  have hm : horizontalRootMeasure G = horizontalRootMeasure U := by
    simp only [horizontalRootMeasure,horizontalRootPatch,he]
  rw [hm]

theorem homogeneous_seed_law_eq_original (B : GeneratorBounds t) (label : Bool) :
    (homogeneousExperiment B label).law = μ B label := by
  change physicalRootProbability (homogeneousExperiment B label).graft = _
  apply probability_of_same_root
  rw [homogeneousExperiment_graft]
  exact suffixRoot_zero_eq_mixedRoot B (P label)

theorem homogeneous_suffix_law_eq_original (B : GeneratorBounds t) (label : Bool) (n : ℕ) :
    (shiftedExperiment B (P label) n).law = μ B label := by
  change physicalRootProbability (shiftedExperiment B (P label) n).graft = _
  apply probability_of_same_root
  rw [shiftedExperiment_graft]
  change suffixRoot B (P label) n = horizontalRoot (mixedGraft B (P label))
  rw [← suffixRoot_zero_eq_mixedRoot B (P label)]
  exact MixedMatchedReturn.suffixRoot_eq_of_match B
    fun k => (homogeneous_label label (n+k)).trans (homogeneous_label label (0+k)).symm

private theorem root_fiber_univ (B : GeneratorBounds t) (label : Bool) :
    (A B label).atDepth 0 ⁻¹' {(R t label).root} = univ := by
  ext z
  exact iff_true_intro (Subtype.ext (List.length_eq_zero_iff.mp ((A B label).depth 0 z)))

private theorem root_chart_symm (label : Bool) (z : Ambient 3) :
    (physicalPrefixChart (L t label) (R t label).root).symm z = z := by
  have hIndex : (R t label).index (R t label).root = 0 := by
    rw [← (R t label).enumeration_zero, (R t label).index_enumeration]
  unfold physicalPrefixChart
  rw [hIndex,(L t label).numbered.site_zero]
  change OctadicPlacement.unit.chart.symm z = z
  apply OctadicPlacement.unit.chart.injective
  rw [Homeomorph.apply_symm_apply,OctadicPlacement.unit_chart_apply]

private theorem flux_on_prefix_eq_conditioned (B : GeneratorBounds t) (label : Bool)
    {n : ℕ} (a : (R t label).Address) (ha : μ B label ((A B label).atDepth n ⁻¹' {a}) ≠ 0) :
    normalizedPrefixMeasure (μ B label) ((A B label).atDepth n) a =
      normalizeOn (planarEntranceMeasure (mixedGraft_topology B (P label)).2.2.2.1)
        (physicalPrefixAperture (L t label) a) :=
  normalized_physicalPrefix_eq_planar (geometry B (P label)) (A B label)
    (mixedGraft_topology B (P label)).1 (mixedGraft_topology B (P label)).2.2.2.1
    (mixed_ae_coded_window B (P label)) ha

private theorem root_conditioning (B : GeneratorBounds t) (label : Bool) :
    normalizedPrefixMeasure (μ B label) ((A B label).atDepth 0) (R t label).root = μ B label := by
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B (P label)).1
      (mixedGraft_topology B (P label)).2.2.2.1).ne'
  rw [normalizedPrefixMeasure,root_fiber_univ,measure_univ,Measure.restrict_univ,inv_one,one_smul]

theorem root_seed_word_eq (B : GeneratorBounds t) (label : Bool) (k : ℕ) :
    (A B label).word 0 k =ᵐ[μ B label] (homogeneousExperiment B label).code.word 0 k := by
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B (P label)).1
      (mixedGraft_topology B (P label)).2.2.2.1).ne'
  have h := actual_word_chart_agreement B (P label) 0 k (R t label).root rfl
  have hNorm := flux_on_prefix_eq_conditioned B label (n := 0) (R t label).root (by
    rw [root_fiber_univ]
    rw [measure_univ]
    exact one_ne_zero)
  rw [root_conditioning] at hNorm
  rw [hNorm]
  filter_upwards [h] with z hz
  rw [root_chart_symm] at hz
  exact hz

private theorem root_seed_stream_eq (B : GeneratorBounds t) (label : Bool) :
    stream (A B label) =ᵐ[μ B label] stream (homogeneousExperiment B label).code := by
  filter_upwards [ae_all_iff.mpr (root_seed_word_eq B label)] with z hz
  have h := stream_of_word_chart (A B label) (homogeneousExperiment B label).code (n := 0) hz
  funext j
  have hj := congrFun h j
  change stream (A B label) z (0+j) = stream (homogeneousExperiment B label).code z j at hj
  rwa [Nat.zero_add] at hj

private theorem shifted_seed_word_eq (B : GeneratorBounds t) (label : Bool) (n k : ℕ) :
    (shiftedExperiment B (P label) n).code.word 0 k =ᵐ[μ B label]
      (homogeneousExperiment B label).code.word 0 k := by
  let h := roundedNodeHeight t
  let p := P label
  have hCov (i : ℕ) : ∀ᵐ z ∂μ B label, z ∈ (suffixLayout h p i).addressCoverage := by
    rw [← homogeneous_suffix_law_eq_original B label i]
    change ∀ᵐ z ∂physicalRootProbability (shiftedExperiment B p i).graft, _
    rw [shiftedExperiment_graft]
    exact shifted_ae_addressCoverage B p i
  filter_upwards [hCov n,hCov 0] with z hz hn
  let w := (shiftedCode B p n).atDepth k z
  have hw := (shiftedCode_atDepth_eq_iff B p n k hz w).mp rfl
  have hValid := (MixedMatchedReturn.suffix_valid_iff h w.val (fun j _ =>
    (homogeneous_label label (n+j)).trans (homogeneous_label label (0+j)).symm)).mp w.property
  let w₀ : ShiftedAddress t p 0 := ⟨w.val,hValid⟩
  have hW : z ∈ (suffixLayout h p 0).window w₀ := by
    rw [suffixWindow_eq_wordWindow, ← suffixWindow_eq_wordWindow h p n w]
    exact hw.2
  have he := (shiftedCode_atDepth_eq_iff B p 0 k hn w₀).mpr ⟨hw.1,hW⟩
  simp only [PhysicalAddressCode.word,Nat.zero_add,List.drop_zero]
  change w.val = ((shiftedCode B p 0).atDepth k z).val
  rw [he]

private theorem shifted_seed_stream_eq (B : GeneratorBounds t) (label : Bool) (n : ℕ) :
    stream (shiftedExperiment B (P label) n).code =ᵐ[μ B label]
      stream (homogeneousExperiment B label).code := by
  filter_upwards [ae_all_iff.mpr (shifted_seed_word_eq B label n)] with z hz
  have h := stream_of_word_chart (shiftedExperiment B (P label) n).code
    (homogeneousExperiment B label).code (n := 0) hz
  funext j
  have hj := congrFun h j
  change stream (shiftedExperiment B (P label) n).code z (0+j) =
    stream (homogeneousExperiment B label).code z j at hj
  rwa [Nat.zero_add] at hj

private theorem seedAddressLaw_eq_original_map (B : GeneratorBounds t) (label : Bool) :
    seedAddressLaw B label = (μ B label).map (stream (A B label)) := by
  rw [seedAddressLaw, homogeneous_seed_law_eq_original]
  exact Measure.map_congr (root_seed_stream_eq B label).symm

private theorem futureLaw_prefix_map (B : GeneratorBounds t) (label : Bool) {n : ℕ}
    (w : Fin n → Label (Alphabet t)) (hPos : seedAddressLaw B label (ABG5.addressCylinder w) ≠ 0) :
    ∃ a : (R t label).Address, a.val.length = n ∧
      μ B label ((A B label).atDepth n ⁻¹' {a}) ≠ 0 ∧
      ABG5.addressFutureLaw (seedAddressLaw B label) w =
        (normalizedPrefixMeasure (μ B label) ((A B label).atDepth n) a).map
          (ABG5.addressShift n ∘ stream (A B label)) := by
  let A₀ := A B label
  let Z := ABG5.addressCylinder w
  let f := stream A₀
  have hf := measurable_stream A₀
  have hZ : MeasurableSet Z := ABG5.addressFiltration.le n _ (ABG5.measurableSet_addressCylinder w)
  rw [seedAddressLaw_eq_original_map, Measure.map_apply hf hZ] at hPos
  have hne : (f ⁻¹' Z).Nonempty := nonempty_iff_ne_empty.mpr (fun h => hPos (h ▸ measure_empty))
  obtain ⟨z,hz⟩ := hne
  let a := A₀.atDepth n z
  have hzW : ABG5.addressPrefix n (f z) = w := hz
  have hSet : f ⁻¹' Z = A₀.atDepth n ⁻¹' {a} := by
    ext y
    change ABG5.addressPrefix n (f y) = w ↔ A₀.atDepth n y = a
    rw [← hzW, ← List.ofFn_inj]
    have he (x : Ambient 3) : List.ofFn (ABG5.addressPrefix n (f x)) = A₀.word 0 n x := by
      rw [word_eq_ofFn_stream]
      congr 1
      funext j
      change stream A₀ x j = stream A₀ x (0+j)
      rw [Nat.zero_add]
    rw [he,he]
    simp only [PhysicalAddressCode.word,Nat.zero_add,List.drop_zero,Subtype.ext_iff,a]
  refine ⟨a,A₀.depth n z,hSet ▸ hPos,?_⟩
  rw [seedAddressLaw_eq_original_map, ABG5.addressFutureLaw, Measure.map_apply hf hZ,
    Measure.restrict_map hf hZ, Measure.map_map (ABG5.measurable_addressShift n) hf,
    hSet, normalizedPrefixMeasure, Measure.map_smul _ ((ABG5.measurable_addressShift n).comp hf).aemeasurable]

/-- The actual complete homogeneous address law satisfies the uniform
two-sided future comparison at every positive finite history. -/
theorem homogeneous_address_power (B : GeneratorBounds t) (label : Bool) :
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ABG5.AddressPowerComparison (seedAddressLaw B label) (seedAddressLaw B label) C θ := by
  obtain ⟨C,θ,hC,hθ,hθ₁,hPow⟩ := homogeneous_aperture_twoSided_power B label
  refine ⟨C,θ,hC,hθ,hθ₁,?_⟩
  intro n w hw S hS
  obtain ⟨a,hLen,ha,hFuture⟩ := futureLaw_prefix_map B label w hw
  let e := (physicalPrefixChart (L t label) a).symm
  let Q := normalizedPrefixMeasure (μ B label) ((A B label).atDepth n) a
  let ν := seedAddressLaw B label
  let E := homogeneousExperiment B label
  have hQ := flux_on_prefix_eq_conditioned B label a ha
  obtain ⟨hUpper,hLower⟩ := hPow a
  rw [← hQ] at hUpper hLower
  let _ : IsProbabilityMeasure (μ B label) := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B (P label)).1
      (mixedGraft_topology B (P label)).2.2.2.1).ne'
  let _ : IsProbabilityMeasure Q := normalizedPrefixMeasure_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  change MeasurePowerBound (Q.map e) (μ B label) C θ at hUpper
  change MeasurePowerBound (μ B label) (Q.map e) C θ at hLower
  have hAeq : ABG5.addressShift n ∘ stream (A B label) =ᵐ[Q]
      stream (shiftedExperiment B (P label) n).code ∘ e := by
    have hWord (k : ℕ) : ∀ᵐ z ∂Q,
        (A B label).word n k z = (shiftedExperiment B (P label) n).code.word 0 k (e z) := by
      rw [show Q = _ from hQ]
      exact actual_word_chart_agreement B (P label) n k a hLen
    filter_upwards [ae_all_iff.mpr hWord] with z hz
    exact stream_of_word_chart (A B label) (shiftedExperiment B (P label) n).code hz
  have hEq : ABG5.addressShift n ∘ stream (A B label) =ᵐ[Q]
      stream E.code ∘ e := by
    apply hAeq.trans
    have hEq' := (hUpper.absolutelyContinuous hθ).ae_le (shifted_seed_stream_eq B label n)
    exact ae_of_ae_map e.measurable.aemeasurable hEq'
  have hMap : ABG5.addressFutureLaw (seedAddressLaw B label) w = (Q.map e).map (stream E.code) := by
    rw [hFuture, Measure.map_map (measurable_stream E.code) e.measurable]
    exact Measure.map_congr hEq
  rw [hMap, seedAddressLaw, homogeneous_seed_law_eq_original]
  exact ⟨(hUpper.map (measurable_stream E.code)) S hS, (hLower.map (measurable_stream E.code)) S hS⟩

private theorem wordWidth_one_eq_letterLogWidth {count : ℕ → ℕ} (b : Label count) :
    PhysicalAddressCode.wordWidth 1 [b] = letterLogWidth b := by
  simp only [PhysicalAddressCode.wordWidth,level_singleton,letterLogWidth,Nat.cast_one,div_one]

private theorem seedAddress_one_letter_mass (B : GeneratorBounds t) (label : Bool)
    (b : Label (Alphabet t)) :
    (seedAddressLaw B label).real {x | x 0 = b} =
      ((A B label).wordLaw (μ B label) 0 1 (R t label).root).real {[b]} := by
  have hM : MeasurableSet {x : ℕ → Label (Alphabet t) | x 0 = b} := by
    change MeasurableSet ((fun x : ℕ → Label (Alphabet t) => x 0) ⁻¹' {b})
    exact measurable_pi_apply 0 (measurableSet_singleton b)
  rw [seedAddressLaw_eq_original_map, map_measureReal_apply (measurable_stream _) hM]
  rw [PhysicalAddressCode.wordLaw,root_conditioning, map_measureReal_apply
    ((A B label).measurable_word 0 1) (measurableSet_singleton _)]
  congr 1
  ext z
  change stream (A B label) z 0 = b ↔ (A B label).word 0 1 z = [b]
  rw [word_one_eq_stream,List.singleton_inj]

/-- The exponential first-letter width tail of the actual homogeneous address law. -/
theorem homogeneous_seed_letter_width_tail (B : GeneratorBounds t) (label : Bool) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ u > 0,
      (seedAddressLaw B label) {x | u < letterLogWidth (x 0)} ≤ ENNReal.ofReal (C*Real.exp (-β*u)) := by
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B (P label)).1
      (mixedGraft_topology B (P label)).2.2.2.1).ne'
  obtain ⟨C,β,hC,hβ,hTail⟩ := mixed_child_width_exponential_tail B (P label)
  have hRoot : μ B label ((A B label).atDepth 0 ⁻¹' {(R t label).root}) ≠ 0 := by
    rw [root_fiber_univ,measure_univ]
    exact one_ne_zero
  refine ⟨C,β,hC,hβ,?_⟩
  intro u hu
  have hh := hTail 0 (R t label).root hRoot u hu
  have hMeas : MeasurableSet {w : Word (Alphabet t) | u < PhysicalAddressCode.wordWidth 1 w} :=
    measurableSet_lt measurable_const (measurable_of_countable _)
  have hMeas' : MeasurableSet {x : ℕ → Label (Alphabet t) | u < letterLogWidth (x 0)} :=
    measurableSet_lt measurable_const
      ((measurable_of_countable (letterLogWidth (count := Alphabet t))).comp (measurable_pi_apply 0))
  change (A B label).wordLaw (μ B label) 0 1 (R t label).root
    {w | u < PhysicalAddressCode.wordWidth 1 w} ≤ _ at hh
  rw [PhysicalAddressCode.wordLaw,root_conditioning, Measure.map_apply ((A B label).measurable_word 0 1) hMeas] at hh
  rw [seedAddressLaw_eq_original_map, Measure.map_apply (measurable_stream _) hMeas']
  convert hh using 2
  ext z
  change u < letterLogWidth (stream (A B label) z 0) ↔
    u < PhysicalAddressCode.wordWidth 1 ((A B label).word 0 1 z)
  rw [word_one_eq_stream, wordWidth_one_eq_letterLogWidth]

/-- The code's one-letter information bound holds on the true normalized
homogeneous address aperture. -/
theorem homogeneous_seed_letter_information_envelope (B : GeneratorBounds t) (label : Bool) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : Label (Alphabet t),
      0 < (seedAddressLaw B label).real {x | x 0 = b} →
      -Real.log ((seedAddressLaw B label).real {x | x 0 = b}) ≤ M*(1+letterLogWidth b) := by
  obtain ⟨M,hM,hInfo⟩ := mixed_child_information_envelope B (P label)
  refine ⟨M,hM,?_⟩
  intro b hb
  rw [seedAddress_one_letter_mass] at hb ⊢
  exact wordWidth_one_eq_letterLogWidth b ▸ hInfo 0 (R t label).root [b] hb

/-- Both genuine homogeneous seeds have information and width limits.
The entropy and width on the stationary address law are the same constants
as the almost-sure limits on the original normalized planar seed. -/
theorem actual_homogeneous_stationary_rates (B : GeneratorBounds t) (label : Bool) :
    ∃ ν : Measure (ℕ → Label (Alphabet t)), IsProbabilityMeasure ν ∧
      Ergodic (ABG5.addressShift 1) ν ∧
      ν ≪ seedAddressLaw B label ∧ seedAddressLaw B label ≪ ν ∧
      Integrable (fun x => letterLogWidth (x 0)) ν ∧
      Summable (fun b => Real.negMulLog (ν.real {x | x 0 = b})) ∧
      let E := homogeneousExperiment B label
      let h := ∫ x, ABG5.addressInfiniteConditionalInformation ν x ∂ν
      let χ := ∫ x, letterLogWidth (x 0) ∂ν
      0 < χ ∧ ∀ᵐ z ∂E.law,
        Tendsto (fun k => blockInformation (E.wordLaw k) k (E.code.word 0 k z)) atTop (𝓝 h) ∧
        Tendsto (fun k => PhysicalAddressCode.wordWidth k (E.code.word 0 k z)) atTop (𝓝 χ) := by
  obtain ⟨C,θ,hC,hθ,_,hPow⟩ := homogeneous_address_power B label
  obtain ⟨Cw,β,hCw,hβ,hTail⟩ := homogeneous_seed_letter_width_tail B label
  obtain ⟨M,hM,hInfo⟩ := homogeneous_seed_letter_information_envelope B label
  obtain ⟨ν,hν,hErg,hFrom,hTo,hWidth,hEntropy⟩ :=
    seed_stationary_from_power_and_root_envelopes B label hC hθ hCw hβ hM hPow hTail hInfo
  let _ := hν
  exact ⟨ν,hν,hErg,hFrom,hTo,hWidth,hEntropy,seed_rates_of_stationary B label hErg hTo hFrom hEntropy hWidth⟩

end
end ABG4.MixedHomogeneousCoding
