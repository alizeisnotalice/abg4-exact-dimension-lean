module

public import ABG4.GridObservations
public import ABG4.TerminalOctadicGrid
public import Harmonic.MeasureDimension
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace ABG4

open Filter Finset Harmonic MeasureTheory Set
open scoped ENNReal NNReal Topology

section Labels

variable {X I : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I]

omit [Fintype I] in
private theorem sum_grid_fibers (μ : Measure X) [IsProbabilityMeasure μ]
    (index : X → I) (hindex : Measurable index) (T : Finset I) :
    (∑ i ∈ T, μ.real (index ⁻¹' {i})) = μ.real (index ⁻¹' (T : Set I)) := by
  classical
  have hUnion : (⋃ i ∈ T, index ⁻¹' {i}) = index ⁻¹' (T : Set I) := by
    ext x
    simp
  rw [← hUnion, measureReal_biUnion_finset]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun x hxi hxj => hij (hxi.symm.trans hxj))
  · exact fun i _ => hindex (measurableSet_singleton i)

/-- A list of good cells bounds the entropy outside its exceptional mass. -/
theorem gridEntropy_le_good_cells (μ : Measure X) [IsProbabilityMeasure μ]
    [Nonempty I] (index : X → I) (hindex : Measurable index) (good : Finset I)
    {L : ℕ} (hL : 0 < L) (hcard : good.card ≤ L) :
    gridEntropy (fun i => μ.real (index ⁻¹' {i})) ≤
      Real.log (2*L) + μ.real (index ⁻¹' (good : Set I)ᶜ)*Real.log (2*Fintype.card I) := by
  classical
  let p (i : I) (_ : Unit) := μ.real (index ⁻¹' {i})
  have hMass : ∑ i, ∑ j, p i j = 1 := by
    simp only [p, Finset.univ_unique, Finset.sum_singleton]
    rw [sum_grid_fibers μ index hindex]
    simp
  have hTransport := grid_transport_bound p (fun _ _ => measureReal_nonneg) hMass
    (fun _ => good) L hL (fun _ => hcard)
  have hMarginal : (fun j : Unit => ∑ i, p i j) = fun _ => (1 : ℝ) := by
    funext j
    cases j
    simpa only [Finset.univ_unique, Finset.sum_singleton] using hMass
  have hExc : (∑ i, ∑ j : Unit, if i ∈ good then 0 else p i j) =
      μ.real (index ⁻¹' (good : Set I)ᶜ) := by
    have h := sum_grid_fibers μ index hindex (Finset.univ.filter fun i => i ∉ good)
    have hSet : (↑(Finset.univ.filter fun i => i ∉ good) : Set I) = (good : Set I)ᶜ := by
      ext x
      simp
    rw [hSet, Finset.sum_filter] at h
    simpa only [p, Finset.univ_unique, Finset.sum_singleton, ite_not] using h
  rw [hMarginal, hExc] at hTransport
  simpa only [p, Finset.univ_unique, Finset.sum_singleton,
    gridEntropy, Real.log_one, mul_zero, neg_zero, sub_zero] using hTransport

end Labels

section Packing

variable {X I C : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype C] [Nonempty C]

/-- Choosing a witness from every good cell gives at most one disjoint
packing of balls per color. -/
theorem gridEntropy_le_colored_ball_mass (μ : Measure X) [IsProbabilityMeasure μ]
    (index : X → I) (hindex : Measurable index) (color : I → C)
    (good : Finset I) (point : I → X) {r v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1)
    (hMass : ∀ i ∈ good, v ≤ μ.real (Metric.ball (point i) r))
    (hDisjoint : ∀ i ∈ good, ∀ j ∈ good, i ≠ j → color i = color j →
      Disjoint (Metric.ball (point i) r) (Metric.ball (point j) r)) :
    gridEntropy (fun i => μ.real (index ⁻¹' {i})) ≤
      Real.log (2*Fintype.card C/v) +
        μ.real (index ⁻¹' (good : Set I)ᶜ)*Real.log (2*Fintype.card I) := by
  classical
  let group (c : C) := good.filter (fun i => color i = c)
  let ball (i : I) := Metric.ball (point i) r
  have hGroup (c : C) : ((group c).card : ℝ) ≤ 1/v := by
    have hDisj : (↑(group c) : Set I).PairwiseDisjoint ball := by
      intro i hi j hj hij
      have ui := Finset.mem_filter.mp hi
      have uj := Finset.mem_filter.mp hj
      exact hDisjoint i ui.1 j uj.1 hij (ui.2.trans uj.2.symm)
    have hBound : (∑ i ∈ group c, μ.real (ball i)) ≤ 1 := by
      rw [← measureReal_biUnion_finset hDisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      exact measureReal_le_one
    have hLower : ∑ i ∈ group c, v ≤ ∑ i ∈ group c, μ.real (ball i) :=
      Finset.sum_le_sum fun i hi => hMass i (Finset.mem_filter.mp hi).1
    rw [Finset.sum_const, nsmul_eq_mul] at hLower
    exact (le_div_iff₀ hv).mpr (hLower.trans hBound)
  have hGoodNat : good.card = ∑ c, (group c).card :=
    Finset.card_eq_sum_card_fiberwise (f := color) (by intro i hi; exact Finset.mem_univ _)
  have hC₁ : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast (Fintype.card_pos (α := C))
  have hGood : (good.card : ℝ) ≤ Fintype.card C/v := by
    rw [hGoodNat, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : C, (1:ℝ)/v :=
        Finset.sum_le_sum fun c _ => hGroup c
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hOne : (1 : ℝ) ≤ Fintype.card C/v := (le_div_iff₀ hv).mpr (by linarith)
  have hL : 0 < max 1 good.card := by positivity
  refine (gridEntropy_le_good_cells μ index hindex good hL (le_max_right _ _)).trans ?_
  apply add_le_add_left
  apply Real.log_le_log (by positivity)
  have hLBound : ((max 1 good.card : ℕ) : ℝ) ≤ Fintype.card C/v := by
    simpa only [Nat.cast_max, Nat.cast_one] using (max_le hOne hGood)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hLBound (by norm_num)

end Packing

section VanishingException

variable {X : Type*} [MeasurableSpace X]

private theorem tendsto_badMass_zero (μ : Measure X) [IsFiniteMeasure μ] (bad : ℕ → Set X)
    (hmeas : ∀ n, MeasurableSet (bad n))
    (hbad : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ bad n) :
    Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) := by
  let tail (n : ℕ) := ⋃ j : ℕ, ⋃ (_ : n ≤ j), bad j
  have hAnti : Antitone tail := by
    intro a b hab x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, hab.trans hj, hx⟩
  have hNull : μ (⋂ n, tail n) = 0 := by
    classical
    have h : ∀ᵐ x ∂μ, x ∉ ⋂ n, tail n := by
      filter_upwards [hbad] with x hx
      obtain ⟨n, hn⟩ := eventually_atTop.mp hx
      intro hAll
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (mem_iInter.mp hAll n)
      exact hn j hj hxj
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp h)
  have hTail := tendsto_measure_iInter_atTop (μ := μ) (s := tail)
    (fun n => (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ : n ≤ j => hmeas j).nullMeasurableSet)
    hAnti ⟨0, measure_ne_top _ _⟩
  rw [hNull] at hTail
  have hReal : Tendsto (fun n => μ.real (tail n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hTail
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    measureReal_mono (fun _ hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩)) hReal

end VanishingException

section Asymptotic

variable {X C : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype C] [Nonempty C]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- For a bounded-support exact-dimensional law, local lower ball masses
control the upper grid entropy rate through any fixed number of colors. -/
theorem eventually_gridEntropy_le_of_exact_dimension
    (μ : Measure X) [IsProbabilityMeasure μ]
    (core : Set X) (hCore : ∀ᵐ x ∂μ, x ∈ core)
    (index : ∀ n, X → I n) (hindex : ∀ n, Measurable (index n)) (color : ∀ n, I n → C)
    (radius : ℕ → ℝ) (hPos : ∀ n, 0 < radius n)
    (hFine : Tendsto radius atTop (𝓝[>] 0))
    (hLog : Tendsto (fun n => -Real.log (radius n)) atTop atTop)
    (hColor : ∀ n {x y}, x ∈ core → y ∈ core →
      index n x ≠ index n y → color n (index n x) = color n (index n y) →
      Disjoint (Metric.ball x (radius n)) (Metric.ball y (radius n)))
    {growth : ℝ} (hGrowth : 0 ≤ growth)
    (hCard : ∀ᶠ n in atTop, Real.log (2*Fintype.card (I n)) ≤ growth*(-Real.log (radius n)))
    {d : ℝ≥0} (hDim : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, gridEntropy (fun i => μ.real (index n ⁻¹' {i})) ≤
      ((d : ℝ)+ε)*(-Real.log (radius n)) := by
  classical
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let a : ℝ≥0 := ⟨(d : ℝ)+δ, add_nonneg d.2 hδ.le⟩
  let v (n : ℕ) := (radius n)^(a : ℝ)
  let good (n : ℕ) : Finset (I n) :=
    Finset.univ.filter fun i => ∃ x ∈ core, index n x = i ∧ v n ≤ μ.real (Metric.ball x (radius n))
  have hWitness (n) (i : I n) (hi : i ∈ good n) :
      ∃ x ∈ core, index n x = i ∧ v n ≤ μ.real (Metric.ball x (radius n)) :=
    (Finset.mem_filter.mp hi).2
  let pick (n : ℕ) (i : I n) : X :=
    if hi : i ∈ good n then (hWitness n i hi).choose else Classical.choice inferInstance
  have hPick (n) (i : I n) (hi : i ∈ good n) :
      pick n i ∈ core ∧ index n (pick n i) = i ∧ v n ≤ μ.real (Metric.ball (pick n i) (radius n)) := by
    simpa only [pick, dite_eq_left hi] using (hWitness n i hi).choose_spec
  let bad (n : ℕ) := index n ⁻¹' (good n : Set (I n))ᶜ
  have hBadMeas (n) : MeasurableSet (bad n) :=
    hindex n ((good n).measurableSet.compl)
  have hBadAE : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ bad n := by
    filter_upwards [hCore, hDim, Measure.support_mem_ae] with x hIn hLocal hSupport
    have hLt : (d : ℝ) < a := by
      change (d : ℝ) < (d : ℝ) + δ
      linarith
    have hs := (eventually_le_ball_of_tendsto_localDimensionQuotient hSupport hLt hLocal).filter_mono hFine
    filter_upwards [hs] with n hn
    have hn' : v n ≤ μ.real (Metric.ball x (radius n)) := by
      change ENNReal.ofReal (radius n) ^ (a : ℝ) ≤ μ (Metric.ball x (radius n)) at hn
      rw [ENNReal.ofReal_rpow_of_pos (hPos n)] at hn
      simpa only [v, Measure.real, ENNReal.toReal_ofReal (Real.rpow_nonneg (hPos n).le _)] using
        (ENNReal.toReal_mono (measure_ne_top μ _) hn)
    have : index n x ∈ good n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hIn, rfl, hn'⟩
    simpa [bad] using this
  have hBad := tendsto_badMass_zero μ bad hBadMeas hBadAE
  have hRsmall : ∀ᶠ n in atTop, radius n < 1 :=
    (hFine.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have hLogSmall : ∀ᶠ n in atTop, Real.log (2*Fintype.card C)/δ ≤ -Real.log (radius n) :=
    hLog.eventually_ge_atTop _
  have hBadSmall : ∀ᶠ n in atTop, μ.real (bad n) < δ/(growth+1) :=
    hBad.eventually (Iio_mem_nhds (div_pos hδ (by linarith)))
  filter_upwards [hRsmall, hLogSmall, hBadSmall, hCard] with n hR hL hB hN
  have hScale : 0 ≤ -Real.log (radius n) := neg_nonneg.mpr (Real.log_nonpos (hPos n).le hR.le)
  have hPack := gridEntropy_le_colored_ball_mass μ (index n) (hindex n) (color n)
    (good n) (pick n) (r := radius n) (v := v n)
    (Real.rpow_pos_of_pos (hPos n) _) (Real.rpow_le_one (hPos n).le hR.le a.2)
    (fun i hi => (hPick n i hi).2.2) ?_
  swap
  · intro i hi j hj hij hcolor
    have hx := hPick n i hi
    have hy := hPick n j hj
    apply hColor n hx.1 hy.1
    · simpa only [hx.2.1, hy.2.1] using hij
    · simpa only [hx.2.1, hy.2.1] using hcolor
  have hColorPos : 0 < (2*Fintype.card C : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hRearrange : Real.log (2*Fintype.card C/v n) =
      Real.log (2*Fintype.card C)+(a : ℝ)*(-Real.log (radius n)) := by
    dsimp only [v]
    rw [Real.log_div hColorPos.ne' (Real.rpow_pos_of_pos (hPos n) _).ne', Real.log_rpow (hPos n)]
    ring
  rw [hRearrange] at hPack
  have hConst : Real.log (2*Fintype.card C) ≤ δ*(-Real.log (radius n)) := by
    simpa only [mul_comm (-Real.log (radius n)) δ] using (div_le_iff₀ hδ).mp hL
  have hBadBound : μ.real (bad n)*growth ≤ δ := by
    have hG : μ.real (bad n)*(growth+1) ≤ δ := (lt_div_iff₀ (by linarith)).mp hB |>.le
    linarith [measureReal_nonneg (μ := μ) (s := bad n)]
  have hTailBound : μ.real (bad n)*Real.log (2*Fintype.card (I n)) ≤ δ*(-Real.log (radius n)) := by
    calc
      _ ≤ μ.real (bad n)*(growth*(-Real.log (radius n))) := mul_le_mul_of_nonneg_left hN measureReal_nonneg
      _ = (μ.real (bad n)*growth)*(-Real.log (radius n)) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hBadBound hScale
  change gridEntropy _ ≤ Real.log (2*Fintype.card C)+(a : ℝ)*(-Real.log (radius n)) +
    μ.real (bad n)*Real.log (2*Fintype.card (I n)) at hPack
  calc
    _ ≤ δ*(-Real.log (radius n)) + (a : ℝ)*(-Real.log (radius n)) + δ*(-Real.log (radius n)) :=
      hPack.trans (add_le_add (add_le_add hConst le_rfl) hTailBound)
    _ = _ := by change δ*_ + ((d : ℝ)+δ)*_ + δ*_ = _; dsimp [δ]; ring

end Asymptotic


section Octadic

open TerminalOctadicGrid

theorem neg_log_terminal_radius (n : ℕ) : -Real.log (radius n) = (n : ℝ)*Real.log 8 := by
  simp [radius, Real.log_inv, Real.log_pow]

private theorem terminal_radius_tendsto : Tendsto radius atTop (𝓝[>] 0) := by
  have hR : Tendsto (fun n : ℕ => ((8 : ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall radius_pos⟩
  change Tendsto (fun n : ℕ => ((8 : ℝ)^n)⁻¹) atTop (𝓝 0)
  simpa only [inv_pow] using hR

/-- The actual cubic grid on the bounded Euclidean aperture has upper entropy
rate at most the almost-everywhere local dimension. -/
theorem eventually_octadic_terminalEntropy_le (μ : Measure Point) [IsProbabilityMeasure μ]
    (hCore : ∀ᵐ x ∂μ, x ∈ cube)
    {d : ℝ≥0} (hDim : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, gridEntropy (fun i => μ.real (label n ⁻¹' {i})) ≤
      ((d : ℝ)+ε)*((n : ℝ)*Real.log 8) := by
  have hLog : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hLogLim : Tendsto (fun n => -Real.log (radius n)) atTop atTop := by
    simp only [neg_log_terminal_radius]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hLog
  have hCard : ∀ᶠ n in atTop, Real.log (2*Fintype.card (Alphabet n)) ≤
      7*(-Real.log (radius n)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnat : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsmall := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 8)
    have h8 : 0 < (8:ℝ)^n := pow_pos (by norm_num) n
    rw [neg_log_terminal_radius, card_alphabet, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (pow_pos (mul_pos (by norm_num) h8) _).ne',
      Real.log_pow, Real.log_mul (by norm_num) h8.ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hnat hLog.le]
  have h := eventually_gridEntropy_le_of_exact_dimension μ cube hCore label measurable_label
    (fun _ => color) radius radius_pos terminal_radius_tendsto hLogLim
    (fun _ _ _ hx hy => disjoint_ball_of_color_eq hx hy) (by norm_num : (0 : ℝ) ≤ 7)
    hCard hDim ε hε
  simpa only [neg_log_terminal_radius] using h

/-- A lower estimate for the coarsened terminal grid transfers normalized
decrements to the true homogeneous dimension. -/
theorem terminal_decrement_le_dimension_rate (μ : Measure Point) [IsProbabilityMeasure μ]
    (hCore : ∀ᵐ x ∂μ, x ∈ cube)
    {d : ℝ≥0} (hDim : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ)))
    (cutoff : ℕ → ℕ) (hCut : Tendsto cutoff atTop atTop) (hcut : ∀ m, cutoff m ≤ m)
    (E : ℕ → ℝ)
    (hLower : ∀ ε > 0, ∀ᶠ m in atTop,
      (2*Real.log 8+E m-ε)*(m : ℝ) ≤ gridEntropy (fun i => μ.real (label (cutoff m) ⁻¹' {i})))
    (x : ℝ) (hx : ∀ᶠ m in atTop, x ≤ E m) : x ≤ ((d : ℝ)-2)*Real.log 8 := by
  by_contra! hgap
  let ε := (x-((d : ℝ)-2)*Real.log 8)/(2*(1+Real.log 8))
  have hLog : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hDenom : 0 < 2*(1+Real.log (8 : ℝ)) := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) hDenom
  have hBalance : x-((d : ℝ)-2)*Real.log 8 = ε*(2*(1+Real.log 8)) := by
    exact (div_mul_cancel₀ _ hDenom.ne').symm
  have hUpper := hCut.eventually (eventually_octadic_terminalEntropy_le μ hCore hDim ε hε)
  have hReady := hUpper.and ((hLower ε hε).and (hx.and (eventually_gt_atTop (0 : ℕ))))
  obtain ⟨m, hUp, hLo, hX, hm⟩ := hReady.exists
  have hCast : (cutoff m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcut m
  have hUp' := hUp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hCast hLog.le) (add_nonneg d.2 hε.le))
  rw [show ((d : ℝ)+ε)*((m : ℝ)*Real.log 8) = (((d : ℝ)+ε)*Real.log 8)*(m : ℝ) by ring] at hUp'
  have hCoeff := le_of_mul_le_mul_right (hLo.trans hUp') (Nat.cast_pos.mpr hm)
  nlinarith [mul_pos hε (show 0 < 1+Real.log (8 : ℝ) by linarith)]

end Octadic

end ABG4
