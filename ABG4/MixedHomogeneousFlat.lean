module

public import ABG4.MixedShiftedPower
public import ABG4.PhysicalMixedLayoutIntegration

@[expose] public section

namespace ABG4.MixedHomogeneousFlat

open Filter Harmonic MeasureTheory Metric MixedLongRunTransfer MixedPrefixGeometry
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

variable {t : Ambient 2 → ℝ}

local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩
local instance addressMeasurableSpace {count : ℕ → ℕ} (R : Rules count) :
    MeasurableSpace R.Address := ⊤
local instance addressMeasurableSingletonClass {count : ℕ → ℕ} (R : Rules count) :
    MeasurableSingletonClass R.Address := ⟨fun _ => trivial⟩

private abbrev R₀ (t : Ambient 2 → ℝ) := rules (roundedNodeHeight t) 0
private abbrev L₀ (t : Ambient 2 → ℝ) := layout (roundedNodeHeight t) 0
private abbrev A₀ (B : GeneratorBounds t) := PhysicalAddressCode.ofGeometry (geometry B 0)
private abbrev μ₀ (B : GeneratorBounds t) := physicalRootProbability (mixedGraft B 0)

private theorem flat_normalization (B : GeneratorBounds t) :
    μ₀ B = horizontalRootMeasure (mixedGraft B 0) := by
  let _ := FlatRate.horizontalRootMeasure_flat_probability (flat_actual_graft_root B)
  change (horizontalRootMeasure (mixedGraft B 0) univ)⁻¹ • _ = _
  rw [measure_univ, inv_one, one_smul]

private theorem flat_ae_height_zero (B : GeneratorBounds t) :
    ∀ᵐ x ∂μ₀ B, x.ofLp 2 = 0 := by
  rw [flat_normalization, FlatRate.horizontalRootMeasure_flat (flat_actual_graft_root B)]
  apply (ae_map_iff (continuous_planeEmbed 2).measurable.aemeasurable
    ((isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).measurableSet)).mpr
  exact ae_of_all _ FlatRate.planeEmbed_height

private theorem planeEmbed_footprint_mem_closure {q : Ambient 2} (hq : q ∈ rootFootprint) :
    planeEmbed q ∈ closure horizontalPyramid := by
  let f (a : ℝ) := planeEmbed (a • q)
  have hf : Continuous f := (continuous_planeEmbed 2).comp (continuous_id.smul continuous_const)
  have hq' (j : Fin 2) : |q.ofLp j| ≤ (1/2:ℝ) := by
    have h : q.ofLp j ∈ Icc (-(1/2:ℝ)) (1/2) := hq j (mem_univ j)
    exact abs_le.mpr h
  have hSub : f '' Ioo (0:ℝ) 1 ⊆ horizontalPyramid := by
    rintro _ ⟨a,ha,rfl⟩ j
    change |(planeEmbed (a • q)).ofLp 2| <
      (1/5:ℝ)*(1/2-|(planeEmbed (a • q)).ofLp j.castSucc|)
    rw [FlatRate.planeEmbed_height, FlatRate.planeEmbed_coordinate,
      PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha.1, abs_zero]
    have hlt : a*|q.ofLp j| < 1/2 :=
      (mul_le_mul_of_nonneg_left (hq' j) ha.1.le).trans_lt
        (by nlinarith only [ha.2])
    linarith only [hlt]
  apply closure_mono hSub
  apply image_closure_subset_closure_image hf
  refine ⟨1, ?_, by simp [f]⟩
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  exact ⟨by norm_num, le_rfl⟩

private theorem flat_window_ae_cylinder (B : GeneratorBounds t) (a : (R₀ t).Address) :
    (L₀ t).window a =ᵐ[μ₀ B]
      FlatRate.cylinder ((L₀ t).numbered.site ((R₀ t).index a)).placement := by
  let L := L₀ t
  let G := geometry B 0
  let s := (L.numbered.site ((R₀ t).index a)).placement
  have hS : FlatRate.Horizontal s :=
    FlatRate.horizontal_flat_tree (positiveProfile B) (tree t 0) (actual_localFacetGeometry B 0) _
  have hClose : FlatRate.cylinder s ⊆ closure (L.window a) := by
    rintro _ ⟨u,⟨q,hq,rfl⟩,rfl⟩
    change s.chart (planeEmbed q) ∈ closure (s.chart '' horizontalPyramid)
    rw [← s.chart.image_closure]
    exact mem_image_of_mem _ (planeEmbed_footprint_mem_closure hq)
  filter_upwards [flat_ae_height_zero B, mixed_ae_addressCoverage B 0] with x hx hCov
  constructor
  · rintro ⟨u,hu,rfl⟩
    have huZ : u.ofLp 2 = 0 := by
      change (s.place u).ofLp 2 = 0 at hx
      rw [hS.place_height, mul_eq_zero] at hx
      exact hx.resolve_left (octadicScale_pos _).ne'
    have hPlane : planeEmbed (dropLast u) = u := planeEmbed_dropLast_of_last_zero huZ
    have hFoot : dropLast u ∈ rootFootprint := by
      intro j _
      have hAbs : |(dropLast u).ofLp j| ≤ 1/2 := by
        have h := horizontalPyramid_subset_openFootprintWindow hu j
        exact h.le
      exact abs_le.mp hAbs
    exact ⟨u,⟨dropLast u,hFoot,hPlane⟩,rfl⟩
  · intro hc
    obtain ⟨v,hLen,hWin⟩ := hCov a.val.length
    by_cases hEq : v = a
    · exact hEq ▸ hWin
    · have hD := G.windows_disjoint_of_length hLen hEq
      have hSub : L.window a ⊆ (L.window v)ᶜ :=
        fun _ hy h => disjoint_left.mp hD h hy
      exact ((closure_minimal hSub (L.isOpen_window v).isClosed_compl (hClose hc)) hWin).elim

private theorem flat_address_mass (B : GeneratorBounds t) {n : ℕ} (a : (R₀ t).Address)
    (ha : a.val.length = n) :
    μ₀ B ((A₀ B).atDepth n ⁻¹' {a}) = ENNReal.ofReal ((octadicScale (level a.val))^2) := by
  have hA := (geometry B 0).measure_addressAt_fiber (μ₀ B) (mixed_ae_addressCoverage B 0) ha
  change μ₀ B ((A₀ B).atDepth n ⁻¹' {a}) = _ at hA
  rw [hA, measure_congr (flat_window_ae_cylinder B a), flat_normalization]
  have h := flat_actual_cylinder_mass B ((R₀ t).index a)
  rw [← ((L₀ t).site_metrics a).1]
  exact h

private theorem flat_root_fiber (B : GeneratorBounds t) :
    ((A₀ B).atDepth 0 ⁻¹' {(R₀ t).root}) = univ := by
  ext z
  exact iff_true_intro (Subtype.ext (List.length_eq_zero_iff.mp ((A₀ B).depth 0 z)))

private theorem flat_root_conditioning (B : GeneratorBounds t) :
    normalizedPrefixMeasure (μ₀ B) ((A₀ B).atDepth 0) (R₀ t).root = μ₀ B := by
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B 0).1
      (mixedGraft_topology B 0).2.2.2.1).ne'
  rw [normalizedPrefixMeasure, flat_root_fiber, measure_univ, Measure.restrict_univ, inv_one, one_smul]

private theorem flat_word_observed_mass (B : GeneratorBounds t) (k : ℕ) (z : Ambient 3) :
    ((A₀ B).wordLaw (μ₀ B) 0 k (R₀ t).root).real {(A₀ B).word 0 k z} =
      (octadicScale (level ((A₀ B).word 0 k z)))^2 := by
  rw [PhysicalAddressCode.wordLaw, flat_root_conditioning, map_measureReal_apply
    ((A₀ B).measurable_word 0 k) (measurableSet_singleton _)]
  have hSet : (A₀ B).word 0 k ⁻¹' {(A₀ B).word 0 k z} =
      (A₀ B).atDepth k ⁻¹' {(A₀ B).atDepth k z} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, PhysicalAddressCode.word, Nat.zero_add, List.drop_zero,
      Subtype.ext_iff]
  rw [hSet, measureReal_def, flat_address_mass B _ ((A₀ B).depth k z),
    ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [PhysicalAddressCode.word, Nat.zero_add, List.drop_zero]

private theorem flat_word_observed_information (B : GeneratorBounds t) (k : ℕ) (z : Ambient 3) :
    blockInformation ((A₀ B).wordLaw (μ₀ B) 0 k (R₀ t).root) k ((A₀ B).word 0 k z) =
      2*PhysicalAddressCode.wordWidth k ((A₀ B).word 0 k z) := by
  rw [blockInformation, flat_word_observed_mass, PhysicalAddressCode.wordWidth, Real.log_pow]
  rw [octadicScale, Real.log_inv, Real.log_pow]
  ring

open scoped Classical in
private theorem flat_wordLaw_atom (B : GeneratorBounds t) (n : ℕ) (a : (R₀ t).Address)
    (ha : a.val.length = n) (w : Word (Alphabet t)) :
    ((A₀ B).wordLaw (μ₀ B) n 1 a).real {w} =
      if w.length = 1 ∧ Valid (R₀ t).allowed w then (octadicScale (level w))^2 else 0 := by
  classical
  let A := A₀ B
  let μ := μ₀ B
  let R := R₀ t
  let P := A.atDepth n ⁻¹' {a}
  let S := A.word n 1 ⁻¹' {w}
  have hMeas : MeasurableSet S := (A.measurable_word n 1) (measurableSet_singleton _)
  have hReal :
      (A.wordLaw μ n 1 a).real {w} = (μ (S ∩ P)).toReal / (μ P).toReal := by
    rw [PhysicalAddressCode.wordLaw, map_measureReal_apply (A.measurable_word n 1)
      (measurableSet_singleton _)]
    change (normalizedPrefixMeasure μ (A.atDepth n) a).real S = _
    rw [normalizedPrefixMeasure, measureReal_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply hMeas, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  change (A.wordLaw μ n 1 a).real {w} = _
  rw [hReal]
  by_cases hw : w.length = 1 ∧ Valid R.allowed w
  · rw [ite_eq_left hw]
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw.1
    have hb₀ := (Valid.append_singleton_iff.mp (show Valid R.allowed ([] ++ [b]) from hw.2)).2
    have hb : R.allowed a.val b := by
      change (mark _ b).high ↔ highLabel 0 a.val.length
      exact ⟨fun h => (FlatRate.not_highLabel_zero 0 (hb₀.mp h)).elim,
        fun h => (FlatRate.not_highLabel_zero _ h).elim⟩
    let v := R.extend a hb
    have hvLen : v.val.length = n+1 := by simp [v, Rules.extend, ha]
    have hSet : S ∩ P = A.atDepth (n+1) ⁻¹' {v} := by
      ext z
      constructor
      · rintro ⟨hzW, hza⟩
        change A.word n 1 z = [b] at hzW
        change A.atDepth n z = a at hza
        change A.atDepth (n+1) z = v
        apply Subtype.ext
        rw [← A.append_word n 1 z, hza, hzW]
        rfl
      · intro hz
        change A.atDepth (n+1) z = v at hz
        have hza : A.atDepth n z = a := by
          apply Subtype.ext
          rw [← A.take_atDepth (Nat.le_succ n) z, hz]
          change (a.val ++ [b]).take n = a.val
          rw [← ha, List.take_left]
        refine ⟨?_, hza⟩
        change (A.atDepth (n+1) z).val.drop n = [b]
        rw [hz]
        change (a.val ++ [b]).drop n = [b]
        rw [← ha, List.drop_left]
    rw [hSet, show μ P = _ from flat_address_mass B a ha, flat_address_mass B v hvLen,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]
    change (octadicScale (level (a.val ++ [b])))^2 / (octadicScale (level a.val))^2 = _
    rw [level_append, octadicScale_add, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (octadicScale_pos _).ne')]
  · rw [ite_eq_right hw]
    have hSet : S ∩ P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hzW,hza⟩
      change A.word n 1 z = w at hzW
      apply hw
      refine ⟨hzW ▸ A.word_length n 1 z, ?_⟩
      have hlen : (A.word n 1 z).length = 1 := A.word_length n 1 z
      obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hlen
      have he := A.append_word n 1 z
      change A.atDepth n z = a at hza
      rw [hza,hb] at he
      have hv : Valid R.allowed (a.val ++ [b]) := he.symm ▸ (A.atDepth (n+1) z).property
      have hbA := (Valid.append_singleton_iff.mp hv).2
      have hb₀ : R.allowed [] b := by
        change (mark _ b).high ↔ highLabel 0 0
        exact ⟨fun h => (FlatRate.not_highLabel_zero _ (hbA.mp h)).elim,
          fun h => (FlatRate.not_highLabel_zero _ h).elim⟩
      rw [← hzW,hb]
      exact Valid.child Valid.root hb₀
    rw [hSet, measure_empty, ENNReal.toReal_zero, zero_div]

private theorem flat_wordLaw_one (B : GeneratorBounds t) (n : ℕ) (a : (R₀ t).Address)
    (ha : a.val.length = n) :
    (A₀ B).wordLaw (μ₀ B) n 1 a = (A₀ B).wordLaw (μ₀ B) 0 1 (R₀ t).root := by
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B 0).1
      (mixedGraft_topology B 0).2.2.2.1).ne'
  let _ := (A₀ B).wordLaw_isProbabilityMeasure (k := 1)
    (show μ₀ B ((A₀ B).atDepth n ⁻¹' {a}) ≠ 0 by
      rw [flat_address_mass B a ha]
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (octadicScale_pos _))).ne')
  let _ := (A₀ B).wordLaw_isProbabilityMeasure (k := 1)
    (show μ₀ B ((A₀ B).atDepth 0 ⁻¹' {(R₀ t).root}) ≠ 0 by rw [flat_root_fiber, measure_univ]; simp)
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((A₀ B).wordLaw (μ₀ B) n 1 a).real {w} =
    ((A₀ B).wordLaw (μ₀ B) 0 1 (R₀ t).root).real {w}
  rw [flat_wordLaw_atom B n a ha, flat_wordLaw_atom B 0 (R₀ t).root rfl]

private theorem flat_original_rate (B : GeneratorBounds t) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ᵐ z ∂μ₀ B,
      Tendsto (fun k => blockInformation ((A₀ B).wordLaw (μ₀ B) 0 k (R₀ t).root) k
        ((A₀ B).word 0 k z)) atTop (𝓝 (2*χ)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k ((A₀ B).word 0 k z)) atTop (𝓝 χ) := by
  let A := A₀ B
  let μ := μ₀ B
  let χ := ∫ w, PhysicalAddressCode.wordWidth 1 w ∂(A.wordLaw μ 0 1 (R₀ t).root)
  let X := clockIncrement A.clock
  let _ : IsProbabilityMeasure μ :=
    physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos (mixedGraft_topology B 0).1
      (mixedGraft_topology B 0).2.2.2.1).ne'
  obtain ⟨M⟩ := mixed_step_moments B 0
  have hLp : ∀ n, MemLp (X n) 2 μ := M.clockLp
  have hInt (n : ℕ) : Integrable (X n) μ := (hLp n).integrable (by norm_num)
  have hCE (n : ℕ) : ∀ᵐ z ∂μ, μ[X n | A.filtration n] z = χ := by
    have h := A.ae_conditional_clock_block_of_wordMeans (μ := μ) 1 n hInt
      (fun r => r = χ) (by
        intro a ha
        have hne : (A.atDepth (n*1) ⁻¹' {a}).Nonempty :=
          nonempty_iff_ne_empty.mpr (fun hz => ha (hz ▸ measure_empty))
        obtain ⟨z,hz⟩ := hne
        have hz' : A.atDepth (n*1) z = a := hz
        have hlen : a.val.length = n := by rw [← hz',A.depth,Nat.mul_one]
        rw [Nat.mul_one, flat_wordLaw_one B n a hlen])
    have hEq : scheduleBlock X 1 n = X n := by
      ext z
      simp [scheduleBlock]
    simpa only [X, Nat.mul_one, hEq] using h
  have hVar (n : ℕ) : ∫ z, (X n z)^2 ∂μ ≤ M.variance := by
    rw [← integral_condExp (A.filtration.le n)]
    have hl := A.ae_conditional_clock_secondMoment hLp (fun n a ha => (M.contraction n a ha).2) n
    have hi := integral_mono_ae (integrable_condExp (μ := μ) (m := A.filtration n))
      (integrable_const M.variance) hl
    simpa [X, integral_const, measureReal_def] using hi
  have hStrong := conditional_block_strong_law A.filtration X A.clockIncrement_adapted
    hLp M.nonnegative hVar
  have hWidth : ∀ᵐ z ∂μ, Tendsto (fun k => PhysicalAddressCode.wordWidth k (A.word 0 k z))
      atTop (𝓝 χ) := by
    filter_upwards [hStrong, ae_all_iff.mpr hCE] with z hzc hz
    have he (k : ℕ) :
        (∑ i ∈ Finset.range k, (X i z - μ[X i | A.filtration i] z))/(k:ℝ) =
          PhysicalAddressCode.wordWidth k (A.word 0 k z) - χ*((k:ℝ)/(k:ℝ)) := by
      simp_rw [hz]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range, sub_div]
      have h := A.scheduleBlock_clock_eq_wordWidth k 0 z
      simp [scheduleBlock] at h
      rw [h]
      ring
    simp_rw [he] at hzc
    have hI : Tendsto (fun k : ℕ => χ*((k:ℝ)/(k:ℝ))) atTop (𝓝 χ) := by
      apply (tendsto_const_nhds (x := χ)).congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
      rw [div_self (Nat.cast_ne_zero.mpr (zero_lt_one.trans_le hk).ne'), mul_one]
    simpa only [sub_add_cancel, zero_add] using hzc.add hI
  have hχ : 0 < χ := by
    obtain ⟨z,hz⟩ := hWidth.exists
    have hbd : ∀ᶠ k : ℕ in atTop, Real.log 8 ≤ PhysicalAddressCode.wordWidth k (A.word 0 k z) := by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
      have hL := length_le_level (A.word 0 k z)
      rw [A.word_length] at hL
      exact (le_div_iff₀ (by exact_mod_cast zero_lt_one.trans_le hk)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (Real.log_pos (by norm_num : (1:ℝ) < 8)).le])
    exact (Real.log_pos (by norm_num : (1:ℝ) < 8)).trans_le
      (le_of_tendsto_of_tendsto tendsto_const_nhds hz hbd)
  refine ⟨χ,hχ,?_⟩
  filter_upwards [hWidth] with z hz
  refine ⟨?_,hz⟩
  simp_rw [flat_word_observed_information]
  exact hz.const_mul 2

private theorem flat_seed_law (B : GeneratorBounds t) : (homogeneousExperiment B false).law = μ₀ B := by
  change normalizedHorizontalRootMeasure (homogeneousExperiment B false).graft =
    normalizedHorizontalRootMeasure (mixedGraft B 0)
  unfold normalizedHorizontalRootMeasure
  have hh : horizontalRoot (homogeneousExperiment B false).graft = horizontalRoot (mixedGraft B 0) := by
    rw [homogeneousExperiment_graft]
    exact suffixRoot_zero_eq_mixedRoot B 0
  have hm : horizontalRootMeasure (homogeneousExperiment B false).graft =
      horizontalRootMeasure (mixedGraft B 0) := by
    simp only [horizontalRootMeasure, horizontalRootPatch, hh]
  rw [hm]

private theorem flat_seed_word (B : GeneratorBounds t) (k : ℕ) :
    ∀ᵐ z ∂μ₀ B, (A₀ B).word 0 k z = (homogeneousExperiment B false).code.word 0 k z := by
  have hc := actual_word_chart_agreement B 0 0 k (R₀ t).root rfl
  have hIndex : (R₀ t).index (R₀ t).root = 0 := by
    rw [← (R₀ t).enumeration_zero,(R₀ t).index_enumeration]
  have he (z : Ambient 3) : (physicalPrefixChart (L₀ t) (R₀ t).root).symm z = z := by
    unfold physicalPrefixChart
    rw [hIndex, (L₀ t).numbered.site_zero]
    change OctadicPlacement.unit.chart.symm z = z
    apply OctadicPlacement.unit.chart.injective
    rw [Homeomorph.apply_symm_apply, OctadicPlacement.unit_chart_apply]
  have hNorm := normalized_physicalPrefix_eq_planar (geometry B 0) (A₀ B)
    (mixedGraft_topology B 0).1 (mixedGraft_topology B 0).2.2.2.1 (mixed_ae_coded_window B 0)
    (n := 0) (a := (R₀ t).root) (by
      rw [flat_root_fiber]
      change (μ₀ B) univ ≠ 0
      rw [flat_normalization]
      let _ := FlatRate.horizontalRootMeasure_flat_probability (flat_actual_graft_root B)
      rw [measure_univ]
      exact one_ne_zero)
  rw [flat_root_conditioning] at hNorm
  rw [hNorm]
  filter_upwards [hc] with z hz
  rw [he] at hz
  exact hz

/-- The genuine normalized flat seed has positive width rate, and its
information rate is exactly twice that width rate. -/
theorem actual_flat_homogeneous_rates (B : GeneratorBounds t) :
    ∃ χ : ℝ, 0 < χ ∧ ∀ᵐ z ∂(homogeneousExperiment B false).law,
      Tendsto (fun k => blockInformation ((homogeneousExperiment B false).wordLaw k) k
        ((homogeneousExperiment B false).code.word 0 k z)) atTop (𝓝 (2*χ)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k
        ((homogeneousExperiment B false).code.word 0 k z)) atTop (𝓝 χ) := by
  obtain ⟨χ,hχ,hRate⟩ := flat_original_rate B
  refine ⟨χ,hχ,?_⟩
  have hMeasure (k : ℕ) : (homogeneousExperiment B false).wordLaw k =
      (A₀ B).wordLaw (μ₀ B) 0 k (R₀ t).root := by
    rw [PhysicalRootWordExperiment.wordLaw, flat_seed_law, PhysicalAddressCode.wordLaw, flat_root_conditioning]
    have h : (A₀ B).word 0 k =ᵐ[μ₀ B] (homogeneousExperiment B false).code.word 0 k :=
      flat_seed_word B k
    exact Measure.map_congr h.symm
  rw [flat_seed_law]
  filter_upwards [hRate, ae_all_iff.mpr (flat_seed_word B)] with z hRate' hWord
  simpa only [hMeasure, ← hWord] using hRate'

end
end ABG4.MixedHomogeneousFlat
