module

public import ABG4.BlockMoments
public import Harmonic.PowerRelativeInformation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace ABG4

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Information per generation in the discrete law of a block of length `k`.
Zero-probability words have no effect on its integral under that law. -/
noncomputable def blockInformation {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (k : ℕ) (w : W) : ℝ :=
  -Real.log (μ.real {w}) / (k : ℝ)

/-- A set of large probability in a countable word law contains finitely many
words with probability arbitrarily close to the probability of the set. -/
private theorem exists_finite_typical_words {W : Type*} [MeasurableSpace W]
    [Countable W] [MeasurableSingletonClass W]
    (μ : Measure W) [IsProbabilityMeasure μ] (G : Set W) {ρ : ℝ}
    (hG : μ.real Gᶜ < ρ) :
    ∃ S : Finset W, (↑S : Set W) ⊆ G ∧ μ.real (↑S : Set W)ᶜ < ρ := by
  classical
  let sets (S : Finset W) := (↑S : Set W) ∩ G
  have hmono : Monotone sets := fun _ _ h => inter_subset_inter_left _ h
  have hUnion : ⋃ S, sets S = G := by
    ext w
    constructor
    · intro hw
      obtain ⟨_, hw⟩ := mem_iUnion.mp hw
      exact hw.2
    · intro hw
      exact mem_iUnion.mpr ⟨{w}, by simp, hw⟩
  have hlim : Tendsto (fun S => μ (sets S)) atTop (𝓝 (μ G)) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop hmono
  have hlimReal : Tendsto (fun S => μ.real (sets S)) atTop (𝓝 (μ.real G)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ G)).tendsto.comp hlim
  have hbound : 1 - ρ < μ.real G := by
    rw [probReal_compl_eq_one_sub (Set.to_countable G).measurableSet] at hG
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset W, 1 - ρ < μ.real (sets S) :=
    (hlimReal.eventually (Ioi_mem_nhds hbound)).exists
  let T := S.filter (· ∈ G)
  have hT : (↑T : Set W) = sets S := by
    ext w
    simp [T, sets]
  refine ⟨T, hT ▸ inter_subset_right, ?_⟩
  rw [probReal_compl_eq_one_sub T.finite_toSet.measurableSet, hT]
  linarith

/-- Cauchy–Schwarz controls a restricted first absolute moment by the second
moment and the square root of the exceptional probability. -/
private theorem integral_abs_on_le {W : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsProbabilityMeasure μ] {Y : W → ℝ} (hY : MemLp Y 2 μ) {B : Set W}
    (hB : MeasurableSet B) :
    ∫ w in B, |Y w| ∂μ ≤ Real.sqrt (∫ w, (Y w)^2 ∂μ) * Real.sqrt (μ.real B) := by
  let indicator := B.indicator (fun _ : W => (1 : ℝ))
  have hi : MemLp indicator 2 μ := (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet
  have hi₀ : ∀ w, 0 ≤ indicator w :=
    fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun w => |Y w|) (g := indicator) (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall hi₀) (by simpa [Real.norm_eq_abs] using hY.norm)
    (by simpa using hi)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] at h
  have hleft : (∫ w, |Y w| * indicator w ∂μ) = ∫ w in B, |Y w| ∂μ := by
    rw [← integral_indicator hB]
    congr 1
    funext w
    by_cases hw : w ∈ B <;> simp [indicator, hw]
  have hright : (∫ w, (indicator w)^2 ∂μ) = μ.real B := by
    have hsq : (fun w => (indicator w)^2) = indicator := by
      funext w
      by_cases hw : w ∈ B <;> simp [indicator, hw]
    rw [hsq, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  rwa [hleft, hright] at h

/-- Typicality and a uniform normalized second moment control the error in
a block mean. No independence between letters is required. -/
theorem block_mean_error_le {W : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsProbabilityMeasure μ] {Y : W → ℝ} (hY : MemLp Y 2 μ)
    {c d V : ℝ} (hd : 0 ≤ d) (hV : (∫ w, (Y w)^2 ∂μ) ≤ V)
    {G : Set W} (hG : MeasurableSet G) (hgood : ∀ w ∈ G, |Y w - c| ≤ d) :
    |(∫ w, Y w ∂μ) - c| ≤
      d + Real.sqrt (2 * (V + c^2)) * Real.sqrt (μ.real Gᶜ) := by
  let D (w : W) := Y w - c
  have hD : MemLp D 2 μ := hY.sub (memLp_const c)
  have hbound : (∫ w, (D w)^2 ∂μ) ≤ 2 * (V + c^2) := by
    calc
      _ ≤ ∫ w, 2 * ((Y w)^2 + c^2) ∂μ := by
        apply integral_mono hD.integrable_sq ((hY.integrable_sq.add (integrable_const _)).const_mul _)
        intro w
        dsimp [D]
        nlinarith [sq_nonneg (Y w + c)]
      _ = 2 * ((∫ w, (Y w)^2 ∂μ) + c^2) := by
        rw [integral_const_mul, integral_add hY.integrable_sq (integrable_const _)]
        simp
      _ ≤ _ := by linarith
  have hInt : Integrable D μ := hD.integrable (by norm_num)
  have hintGood : (∫ w in G, |D w| ∂μ) ≤ d := by
    calc
      _ ≤ ∫ w in G, d ∂μ := setIntegral_mono_on hInt.abs.integrableOn
        (integrable_const d).integrableOn hG hgood
      _ = μ.real G * d := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ d := mul_le_of_le_one_left hd measureReal_le_one
  rw [show (∫ w, Y w ∂μ) - c = ∫ w, D w ∂μ by
    rw [integral_sub (hY.integrable (by norm_num)) (integrable_const c)]
    simp]
  calc
    _ ≤ ∫ w, |D w| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm D
    _ = (∫ w in G, |D w| ∂μ) + ∫ w in Gᶜ, |D w| ∂μ :=
      (integral_add_compl hG hInt.abs).symm
    _ ≤ _ := add_le_add hintGood ((integral_abs_on_le hD hG.compl).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)))

/-- On a finite set of positive homogeneous words, atomwise convergence of
the isolated root laws preserves its high mass and its normalized information. -/
private theorem eventually_root_words_typical {W Future : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] {R₀ : Measure W} [IsProbabilityMeasure R₀]
    {R : Future → Measure W} [∀ future, IsProbabilityMeasure (R future)]
    (longRun : Filter Future) (k : ℕ)
    (hroot : ∀ w, 0 < R₀.real {w} →
      Tendsto (fun future => (R future).real {w}) longRun (𝓝 (R₀.real {w})))
    (S : Finset W) (hpos : ∀ w ∈ S, 0 < R₀.real {w})
    {ρ d : ℝ} (hS : R₀.real (↑S : Set W)ᶜ < ρ) (hd : 0 < d) :
    ∀ᶠ future in longRun, (R future).real (↑S : Set W)ᶜ < ρ ∧
      ∀ w ∈ S, |blockInformation (R future) k w - blockInformation R₀ k w| < d := by
  have hmass : Tendsto (fun future => (R future).real (↑S : Set W))
      longRun (𝓝 (R₀.real (↑S : Set W))) := by
    simpa only [sum_measureReal_singleton] using
      tendsto_finsetSum S (fun w hw => hroot w (hpos w hw))
  have hcompl : Tendsto (fun future => (R future).real (↑S : Set W)ᶜ)
      longRun (𝓝 (R₀.real (↑S : Set W)ᶜ)) := by
    simpa only [probReal_compl_eq_one_sub S.finite_toSet.measurableSet] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hmass
  have hinfo : ∀ᶠ future in longRun,
      ∀ w ∈ S, |blockInformation (R future) k w - blockInformation R₀ k w| < d := by
    apply (eventually_all_finset S).mpr
    intro w hw
    have hlog := (Real.continuousAt_log (hpos w hw).ne').tendsto.comp (hroot w (hpos w hw))
    have hlim : Tendsto (fun future => blockInformation (R future) k w) longRun
        (𝓝 (blockInformation R₀ k w)) := hlog.neg.div_const _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) d hd
  exact (hcompl.eventually (Iio_mem_nhds hS)).and hinfo

private theorem normalized_block_information_error {W : Type*} [MeasurableSpace W]
    [Countable W] [MeasurableSingletonClass W] {P R : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {C a : ℝ}
    (hPower : Harmonic.MeasurePowerBound P R C a) (hC : 0 ≤ C) (ha : 0 < a)
    (ha' : a < 1) {k : ℕ} (hk : 0 < k)
    (hRoot : MemLp (blockInformation R k) 2 P) :
    |(∫ w, blockInformation R k w ∂P) -
        (∫ w, blockInformation P k w ∂P)| ≤
      (C ^ (1 / (1 - a)) / (a / (1 - a)) + 1) / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hint : Integrable (fun w => -Real.log (R.real {w})) P := by
    convert (hRoot.integrable (by norm_num)).const_mul (k : ℝ) using 1
    funext w
    rw [blockInformation, mul_div_cancel₀ _ hk']
  obtain ⟨_, hbound⟩ := hPower.discrete_information hC ha ha' hint
  simp only [blockInformation, integral_div, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)

/-- The conditional mean rates converge uniformly over incoming prefixes
in long homogeneous runs. For each sufficiently large word length one
needs only convergence on each positive homogeneous word, rather than
uniform convergence over the countable alphabet. The width function is
the normalized log-width of a word in the shared initial schedule. -/
theorem eventually_conditional_block_rates {W : ℕ → Type*}
    [∀ k, MeasurableSpace (W k)] [∀ k, MeasurableSingletonClass (W k)] [∀ k, Countable (W k)]
    {Future : Type*} {Prefix : Future → Type*} (longRun : Filter Future)
    (R₀ : ∀ k, Measure (W k)) (R : ∀ k, Future → Measure (W k))
    (P : ∀ k (future : Future), Prefix future → Measure (W k))
    [∀ k, IsProbabilityMeasure (R₀ k)]
    [∀ k future, IsProbabilityMeasure (R k future)]
    [∀ k future (incoming : Prefix future), IsProbabilityMeasure (P k future incoming)]
    (width : ∀ k, W k → ℝ) {h χ C a V : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a < 1)
    (homogeneous : ∀ d > 0, ∀ ρ > 0, ∀ᶠ k in atTop,
      (R₀ k).real {w | d < |blockInformation (R₀ k) k w - h| ∨ d < |width k w - χ|} < ρ)
    (rootAtoms : ∀ k w, 0 < (R₀ k).real {w} →
      Tendsto (fun future => (R k future).real {w}) longRun (𝓝 ((R₀ k).real {w})))
    (power : ∀ k, ∀ᶠ future in longRun, ∀ incoming : Prefix future,
      Harmonic.MeasurePowerBound (P k future incoming) (R k future) C a)
    (infoMoment : ∀ k, ∀ᶠ future in longRun, ∀ incoming : Prefix future,
      MemLp (blockInformation (R k future) k) 2 (P k future incoming) ∧
        (∫ w, (blockInformation (R k future) k w)^2 ∂(P k future incoming)) ≤ V)
    (widthMoment : ∀ k, ∀ᶠ future in longRun, ∀ incoming : Prefix future,
      MemLp (width k) 2 (P k future incoming) ∧
        (∫ w, (width k w)^2 ∂(P k future incoming)) ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, 0 < k ∧ ∀ᶠ future in longRun, ∀ incoming : Prefix future,
      |(∫ w, blockInformation (P k future incoming) k w ∂(P k future incoming)) - h| < ε ∧
      |(∫ w, width k w ∂(P k future incoming)) - χ| < ε := by
  let tailError (c x : ℝ) := Real.sqrt (2 * (V + c^2)) * Real.sqrt (C * x ^ a)
  have htail (c : ℝ) : ∀ᶠ x : ℝ in 𝓝 0, tailError c x < ε / 4 := by
    have hcont : Continuous (tailError c) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
        (Real.continuous_rpow_const ha.le)))
    have hzero : tailError c 0 = 0 := by simp [tailError, Real.zero_rpow ha.ne']
    apply hcont.continuousAt.tendsto.eventually (Iio_mem_nhds ?_)
    rw [hzero]
    positivity
  obtain ⟨b, hb, hbball⟩ := Metric.mem_nhds_iff.mp ((htail h).and (htail χ))
  let ρ := b / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsma : tailError h ρ < ε / 4 ∧ tailError χ ρ < ε / 4 := by
    apply hbball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρ]
    dsimp [ρ]
    linarith
  let D := C ^ (1 / (1 - a)) / (a / (1 - a)) + 1
  obtain ⟨K, hK⟩ := exists_nat_gt (D / (ε / 4))
  filter_upwards [homogeneous (ε/4) (by positivity) ρ hρ, eventually_gt_atTop K]
    with k hhom hk
  have hkpos : 0 < k := Nat.zero_le K |>.trans_lt hk
  have hsmallKL : D / (k : ℝ) < ε / 4 := by
    have hk' : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [div_lt_iff₀ (by exact_mod_cast hkpos)]
    have hx := (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp (hK.trans hk')
    rwa [mul_comm] at hx
  let G := {w : W k | 0 < (R₀ k).real {w} ∧
    |blockInformation (R₀ k) k w - h| ≤ ε / 4 ∧ |width k w - χ| ≤ ε / 4}
  have hG : (R₀ k).real Gᶜ < ρ := by
    have heq : Gᶜ =ᵐ[R₀ k]
        {w | ε/4 < |blockInformation (R₀ k) k w - h| ∨ ε/4 < |width k w - χ|} := by
      filter_upwards [Harmonic.ae_singleton_mass_pos (μ := R₀ k)] with w hw
      simp only [mem_compl_iff, G, mem_ofPred_eq, hw, true_and, not_and_or, not_le]
    rwa [measureReal_congr heq]
  obtain ⟨S, hSG, hS⟩ := exists_finite_typical_words (R₀ k) G hG
  refine ⟨hkpos, ?_⟩
  filter_upwards [eventually_root_words_typical longRun k (rootAtoms k) S
    (fun w hw => (hSG hw).1) hS (show 0 < ε / 4 by positivity),
    power k, infoMoment k, widthMoment k] with future hfuture hpower hinfoMoment hwidthMoment
  intro incoming
  let μ := P k future incoming
  have hPower := hpower incoming
  have hcomp : μ.real (↑S : Set (W k))ᶜ ≤ C * ρ ^ a := by
    calc
      _ ≤ C * ((R k future).real (↑S : Set (W k))ᶜ)^a :=
        hPower _ S.finite_toSet.measurableSet.compl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hfuture.1.le ha.le) hC
  obtain ⟨hinfoLp, hinfoV⟩ := hinfoMoment incoming
  obtain ⟨hwidthLp, hwidthV⟩ := hwidthMoment incoming
  have hwidth := block_mean_error_le hwidthLp (show 0 ≤ ε / 4 by positivity) hwidthV
    S.finite_toSet.measurableSet (fun w hw => (hSG hw).2.2)
  have hinfo := block_mean_error_le hinfoLp (show 0 ≤ ε / 2 by positivity) hinfoV
    S.finite_toSet.measurableSet (c := h) (fun w hw => by
      calc
        _ ≤ |blockInformation (R k future) k w - blockInformation (R₀ k) k w| +
              |blockInformation (R₀ k) k w - h| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [hfuture.2 w hw, (hSG hw).2.1])
  have htail' (c : ℝ) :
      Real.sqrt (2 * (V + c^2)) * Real.sqrt (μ.real (↑S : Set (W k))ᶜ) ≤ tailError c ρ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcomp) (Real.sqrt_nonneg _)
  have hdefect := normalized_block_information_error hPower hC ha ha' hkpos hinfoLp
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ |(∫ w, blockInformation μ k w ∂μ) - (∫ w, blockInformation (R k future) k w ∂μ)| +
          |(∫ w, blockInformation (R k future) k w ∂μ) - h| := abs_sub_le _ _ _
      _ < ε := by rw [abs_sub_comm (∫ w, blockInformation μ k w ∂μ)]
                  change _ ≤ D / (k : ℝ) at hdefect
                  linarith [htail' h, hsma.1]
  · linarith [htail' χ, hsma.2]

/-- Uniform one-generation second moments give the same bound for the
normalized sum of every nonempty block. -/
theorem normalized_block_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ) {V : ℝ}
    (hm : ∀ i ∈ s, MemLp (X i) 2 μ) (hV : ∀ i ∈ s, (∫ ω, (X i ω)^2 ∂μ) ≤ V) :
    MemLp (fun ω => (∑ i ∈ s, X i ω) / (s.card : ℝ)) 2 μ ∧
      (∫ ω, ((∑ i ∈ s, X i ω) / (s.card : ℝ))^2 ∂μ) ≤ V := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  obtain ⟨hsum, hbound⟩ := block_second_moment s X hm hV
  refine ⟨?_, ?_⟩
  · simpa only [div_eq_mul_inv, mul_comm] using hsum.const_mul' (s.card : ℝ)⁻¹
  · simp only [div_pow, integral_div]
    exact (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by rwa [mul_comm])

/-- Almost-sure information and log-width rates for a homogeneous address
law imply high typical-word mass in each of its block pushforward laws. -/
theorem homogeneous_block_typicality_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Type*}
    [∀ k, MeasurableSpace (W k)] [∀ k, MeasurableSingletonClass (W k)] [∀ k, Countable (W k)]
    (word : ∀ k, Ω → W k) (hword : ∀ k, Measurable (word k))
    (width : ∀ k, W k → ℝ) {h χ : ℝ}
    (hRates : ∀ᵐ ω ∂μ,
      Tendsto (fun k => blockInformation (μ.map (word k)) k (word k ω)) atTop (𝓝 h) ∧
      Tendsto (fun k => width k (word k ω)) atTop (𝓝 χ)) :
    ∀ d > 0, ∀ ρ > 0, ∀ᶠ k in atTop, (μ.map (word k)).real
      {w | d < |blockInformation (μ.map (word k)) k w - h| ∨ d < |width k w - χ|} < ρ := by
  let rates (k : ℕ) (ω : Ω) : ℝ × ℝ :=
    (blockInformation (μ.map (word k)) k (word k ω), width k (word k ω))
  have hinMeasure : TendstoInMeasure μ rates atTop (fun _ => (h, χ)) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro k
      exact ((measurable_of_countable (fun w =>
        (blockInformation (μ.map (word k)) k w, width k w))).comp
          (hword k)).aestronglyMeasurable
    · filter_upwards [hRates] with ω hw
      exact hw.1.prodMk_nhds hw.2
  intro d hd ρ hρ
  have hsmall := (tendstoInMeasure_iff_measureReal_norm.mp hinMeasure d hd).eventually
    (Iio_mem_nhds hρ)
  filter_upwards [hsmall] with k hk
  rw [map_measureReal_apply (hword k) (Set.to_countable _).measurableSet]
  refine (measureReal_mono (μ := μ) ?_).trans_lt hk
  intro ω hω
  change d < |blockInformation (μ.map (word k)) k (word k ω) - h| ∨
    d < |width k (word k ω) - χ| at hω
  change d ≤ ‖rates k ω - (h, χ)‖
  rw [Prod.norm_def, le_max_iff]
  simpa only [rates, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using
    hω.imp le_of_lt le_of_lt

/-- The uniform error bound for a fixed word along increasingly long
initial runs is convergence along the filter used in the block transfer. -/
theorem tendsto_word_mass_of_long_runs {Future : Type*} (runLength : Future → ℕ)
    (mass : Future → ℝ) (limit : ℝ)
    (h : ∀ δ > 0, ∃ m, ∀ future, m ≤ runLength future → |mass future - limit| < δ) :
    Tendsto mass (comap runLength atTop) (𝓝 limit) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨m, hm⟩ := h δ hδ
  apply eventually_comap.mpr
  filter_upwards [eventually_ge_atTop m] with n hn future heq
  rw [Real.dist_eq]
  exact hm future (heq.symm ▸ hn)

/-- Finitely many homogeneous labels admit a common positive block length
and a common extra run length, with all incoming-prefix quantifiers allowed
inside `property`. The relevant initial run has at least `m + k` labels. -/
theorem exists_common_block_and_run_length {Label : Type*} [Finite Label]
    {Future : Label → Type*} (runLength : ∀ i, Future i → ℕ)
    (property : ∀ i, ℕ → Future i → Prop)
    (eventual : ∀ i, ∀ᶠ k in atTop, 0 < k ∧
      ∀ᶠ future in comap (runLength i) atTop, property i k future) :
    ∃ k > 0, ∃ m, ∀ i (future : Future i),
      m + k ≤ runLength i future → property i k future := by
  classical
  let := Fintype.ofFinite Label
  have hk : ∀ᶠ k : ℕ in atTop, 0 < k ∧
      ∀ i, ∀ᶠ future in comap (runLength i) atTop, property i k future :=
    (eventually_gt_atTop 0).and (eventually_all.mpr fun i => (eventual i).mono fun _ hi => hi.2)
  obtain ⟨k, hkpos, hkfuture⟩ := hk.exists
  have hcutoff (i : Label) : ∃ m : ℕ, ∀ future : Future i,
      m ≤ runLength i future → property i k future := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_comap.mp (hkfuture i))
    exact ⟨m, fun future hf => hm _ hf future rfl⟩
  choose cutoff hcutoff using hcutoff
  refine ⟨k, hkpos, Finset.univ.sup cutoff, fun i future hr => hcutoff i future ?_⟩
  exact (Finset.le_sup (f := cutoff) (Finset.mem_univ i)).trans (by omega)

end ABG4
