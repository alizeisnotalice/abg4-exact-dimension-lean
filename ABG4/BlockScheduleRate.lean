module

public import ABG4.HomogeneousBlocks
public import ABG4.SteadyRuns
public import ABG4.Calibration
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section

namespace ABG4

open Classical Filter Finset MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Number of starts on the step-`k` grid in the exceptional window set. -/
def blockTransitionCount (p : ℝ) (n k K : ℕ) : ℕ :=
  ((range n).filter fun b => b*k ∈ transitionStarts p (n*k) K).card

theorem block_transition_card_le (p : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (K : ℕ) :
    blockTransitionCount p n k K ≤ (transitionStarts p (n*k) K).card := by
  apply card_le_card_of_injOn (fun b : ℕ => b*k)
  · intro b hb
    exact (mem_filter.mp hb).2
  · intro a _ b _ hab
    exact (Nat.mul_right_cancel hk hab)

private theorem tendsto_mul_step {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => n*k) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id

/-- A fixed lookahead affects a vanishing proportion of block starts. -/
theorem block_transition_density (p : ℝ) {k : ℕ} (hk : 0 < k) (K : ℕ) :
    Tendsto (fun n : ℕ => (blockTransitionCount p n k K : ℝ)/n) atTop (𝓝 0) := by
  have h := ((transition_density p K).comp (tendsto_mul_step hk)).const_mul (k:ℝ)
  have H : Tendsto (fun n : ℕ => ((transitionStarts p (n*k) K).card:ℝ)/n) atTop (𝓝 0) := by
    convert h using 1
    · ext n
      simp only [Function.comp_apply, Nat.cast_mul, div_mul_eq_div_div]
      rw [← mul_div_assoc, mul_comm (k:ℝ), mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')]
    · simp
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) H
  exact div_le_div_of_nonneg_right (by exact_mod_cast block_transition_card_le p n hk K)
    (Nat.cast_nonneg n)

private def generationBit (p : ℝ) (n : ℕ) : ℝ := if highLabel p n then 1 else 0

/-- The schedule's counted increments are precisely its generation labels. -/
private theorem prefixCount_step {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    (prefixCount p (n+1) : ℝ) = (prefixCount p n : ℝ) + generationBit p n := by
  let j := n.sqrt
  have hlo : j^2 ≤ n := Nat.sqrt_le' n
  have hhi : n < (j+1)^2 := Nat.lt_succ_sqrt' n
  have square : (j+1)^2 = j^2+(2*j+1) := by ring
  have hnxt : prefixCount p (n+1) = inEpoch p j (n-j^2+1) := by
    by_cases hn : n+1 < (j+1)^2
    · have js : (n+1).sqrt = j := (Nat.eq_sqrt'.2 ⟨by omega, hn⟩).symm
      rw [prefixCount, js, show n+1-j^2 = n-j^2+1 by omega]
    · have he : n+1 = (j+1)^2 := by omega
      have hs : ((j+1)^2).sqrt = j+1 := Nat.sqrt_eq' (j+1)
      rw [he, prefixCount, hs, Nat.sub_self, (epoch_join hp₀ hp₁ (j+1)).1,
        show n-j^2+1 = 2*j+1 by omega, (epoch_join hp₀ hp₁ j).2]
  have htest : quota p j+(n-j^2) < quota p (j+1) ↔ highLabel p n := by
    have hq := (quota_steps hp₀ hp₁ j).1
    change _ ↔ n < j^2+(quota p (j+1)-quota p j)
    omega
  have hmono : inEpoch p j (n-j^2) ≤ inEpoch p j (n-j^2+1) :=
    min_le_min (Nat.add_le_add_left (Nat.le_succ _) _) le_rfl
  have hbit := epoch_bit p j (n-j^2)
  rw [hnxt]
  change (inEpoch p j (n-j^2+1) : ℝ) = (inEpoch p j (n-j^2) : ℝ) + generationBit p n
  by_cases hh : highLabel p n
  · rw [ite_eq_left (htest.mpr hh)] at hbit
    simp only [generationBit, ite_eq_left hh]
    exact_mod_cast (show inEpoch p j (n-j^2+1) = inEpoch p j (n-j^2)+1 by omega)
  · rw [ite_eq_right (fun h => hh (htest.mp h))] at hbit
    simp only [generationBit, ite_eq_right hh, add_zero]
    exact_mod_cast (show inEpoch p j (n-j^2+1) = inEpoch p j (n-j^2) by omega)

private theorem sum_generation_label {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, generationBit p i) = (prefixCount p n : ℝ) := by
  induction n with
  | zero => simp [prefixCount, inEpoch, quota]
  | succ n ih => rw [sum_range_succ, ih, prefixCount_step hp₀ hp₁]

private theorem sum_range_mul_blocks (f : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range (n*k), f i) = ∑ b ∈ range n, ∑ i ∈ range k, f (b*k+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Replacing each block by its first label costs at most its length on an
exceptional start, and costs zero on every other block. -/
theorem block_label_error {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (n : ℕ) {k K : ℕ} (hkK : k ≤ K) :
    |(k:ℝ)*(∑ b ∈ range n, if highLabel p (b*k) then (1:ℝ) else 0)-
      (prefixCount p (n*k):ℝ)| ≤ (k:ℝ)*blockTransitionCount p n k K := by
  change |(k:ℝ)*(∑ b ∈ range n, generationBit p (b*k))-(prefixCount p (n*k):ℝ)| ≤ _
  have hsum :
      (∑ b ∈ range n, ∑ i ∈ range k, (generationBit p (b*k)-generationBit p (b*k+i))) =
        (k:ℝ)*(∑ b ∈ range n, generationBit p (b*k))-(prefixCount p (n*k):ℝ) := by
    rw [← sum_generation_label hp₀ hp₁, sum_range_mul_blocks]
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
  rw [← hsum]
  calc
    _ ≤ ∑ b ∈ range n, |∑ i ∈ range k, (generationBit p (b*k)-generationBit p (b*k+i))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ range n, if b*k ∈ transitionStarts p (n*k) K then (k:ℝ) else 0 := by
      apply sum_le_sum
      intro b hb
      by_cases hbad : b*k ∈ transitionStarts p (n*k) K
      · rw [ite_eq_left hbad]
        calc
          _ ≤ ∑ i ∈ range k, |generationBit p (b*k)-generationBit p (b*k+i)| :=
            abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ range k, (1:ℝ) := by
            apply sum_le_sum
            intro i _
            unfold generationBit
            split_ifs <;> norm_num
          _ = k := by simp
      · rw [ite_eq_right hbad]
        have hb' : b*k ≤ n*k := Nat.mul_le_mul_right k (mem_range.mp hb).le
        have hzero : (∑ i ∈ range k, (generationBit p (b*k)-generationBit p (b*k+i))) = 0 := by
          apply sum_eq_zero
          intro i hi
          have h := no_switch_in_window p hb' hbad (Nat.le_add_right _ _)
            (Nat.add_le_add_left ((mem_range.mp hi).le.trans hkK) _)
          simp [generationBit, h]
        simp [hzero]
    _ = _ := by
      rw [blockTransitionCount, natCast_card_filter, mul_sum]
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp

/-- The frequency of high labels on a fixed positive-step grid converges to `p`. -/
theorem block_label_frequency {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {k : ℕ}
    (hk : 0 < k) : Tendsto (fun n : ℕ =>
      (∑ b ∈ range n, if highLabel p (b*k) then (1:ℝ) else 0)/n) atTop (𝓝 p) := by
  change Tendsto (fun n : ℕ => (∑ b ∈ range n, generationBit p (b*k))/n) atTop (𝓝 p)
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdiff : Tendsto (fun n : ℕ =>
      (∑ b ∈ range n, generationBit p (b*k))/n-(prefixCount p (n*k):ℝ)/(n*k:ℕ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (block_transition_density p hk k)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have heq : (∑ b ∈ range n, generationBit p (b*k))/n-(prefixCount p (n*k):ℝ)/(n*k:ℕ) =
        ((k:ℝ)*(∑ b ∈ range n, generationBit p (b*k))-(prefixCount p (n*k):ℝ))/(n*k:ℕ) := by
      push_cast
      field_simp
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n*k))]
    calc
      _ ≤ ((k:ℝ)*blockTransitionCount p n k k)/(n*k:ℕ) :=
        div_le_div_of_nonneg_right (block_label_error hp₀ hp₁ n le_rfl) (Nat.cast_nonneg (n*k))
      _ = _ := by
        push_cast
        rw [mul_comm (n:ℝ), mul_div_mul_left _ _ hkR]
  convert hdiff.add ((prefix_frequency hp₀ hp₁).comp (tendsto_mul_step hk)) using 1
  · ext n
    simp [Function.comp_apply]
  · simp

/-- Averaging the two label rates on fixed blocks yields their calibrated mixture. -/
theorem block_label_rate {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {k : ℕ}
    (hk : 0 < k) (low high : ℝ) : Tendsto (fun n : ℕ =>
      (∑ b ∈ range n, if highLabel p (b*k) then high else low)/n) atTop (𝓝 (mix p low high)) := by
  have h : Tendsto (fun n : ℕ => low + (high-low)*
      ((∑ b ∈ range n, generationBit p (b*k))/n)) atTop (𝓝 (low+(high-low)*p)) :=
    tendsto_const_nhds.add ((block_label_frequency hp₀ hp₁ hk).const_mul (high-low))
  rw [show low+(high-low)*p = mix p low high by unfold mix; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : (∑ b ∈ range n, if highLabel p (b*k) then high else low) =
      ∑ b ∈ range n, (low+(high-low)*generationBit p (b*k)) := by
    apply sum_congr rfl
    intro b _
    unfold generationBit
    split_ifs <;> ring
  rw [hsum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

end

/-- A uniform second moment makes individual levels sublinear almost surely. -/
theorem ae_tendsto_abs_div_nat_of_uniform_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {M : ℝ}
    (hM : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ ≤ M)
    (hint : ∀ n, Integrable (fun ω => (X n ω) ^ 2) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => |X n ω| / (n : ℝ)) atTop (𝓝 0) := by
  let bad (j n : ℕ) := {ω : Ω | 1 / ((j : ℝ) + 1) < |X n ω| / (n : ℝ)}
  have hbc (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ bad j n := by
    let B := ((j : ℝ) + 1) ^ 2 * M
    have hp : Summable (fun n : ℕ => B * (1 / (n : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left B
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top hp.tsum_ofReal_ne_top (tsum_le_tsum ?_)
    intro n
    change μ (bad j n) ≤ ENNReal.ofReal (B * (1 / (n : ℝ) ^ 2))
    by_cases hn : n = 0
    · subst n
      have he : bad j 0 = ∅ := by
        ext ω
        simp only [bad, Nat.cast_zero, div_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        exact iff_false_intro (not_lt_of_ge (by positivity))
      simp [he]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hj : 0 < (j : ℝ) + 1 := by positivity
    let threshold := ((n : ℝ) / ((j : ℝ) + 1)) ^ 2
    have hthreshold : 0 < threshold := by dsimp [threshold]; positivity
    have hsubset : bad j n ⊆ {ω | threshold ≤ (X n ω) ^ 2} := by
      intro ω hω
      change 1 / ((j : ℝ) + 1) < |X n ω| / (n : ℝ) at hω
      have ht : (n : ℝ) / ((j : ℝ) + 1) < |X n ω| := by
        simpa only [div_mul_eq_mul_div, one_mul] using (lt_div_iff₀ hn').mp hω
      change ((n : ℝ) / ((j : ℝ) + 1)) ^ 2 ≤ (X n ω) ^ 2
      rw [← sq_abs (X n ω)]
      exact pow_le_pow_left₀ (by positivity) ht.le 2
    have hmarkov := (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => sq_nonneg (X n ω)) (hint n) threshold).trans (hM n)
    have hbound : μ.real (bad j n) ≤ M / threshold :=
      (measureReal_mono hsubset).trans ((le_div_iff₀ hthreshold).mpr (by
        simpa only [mul_comm] using hmarkov))
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad j n))]
    apply ENNReal.ofReal_le_ofReal
    refine hbound.trans_eq ?_
    dsimp [threshold, B]
    field_simp
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  apply eventually_atTop.mp
  filter_upwards [hω j] with n hn
  have hle : |X n ω| / (n : ℝ) ≤ 1 / ((j : ℝ) + 1) := le_of_not_gt hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt hj

private theorem tendsto_completeBlockIndex {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => (N / k) * k) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [(Nat.tendsto_div_const_atTop hk.ne').eventually (eventually_ge_atTop M)]
    with N hN
  exact hN.trans (Nat.le_mul_of_pos_right (N / k) hk)

/-- A fixed-length final block contributes a vanishing normalized sum
whenever individual terms grow sublinearly. -/
theorem tendsto_terminalBlock_difference {x : ℕ → ℝ}
    (hx : Tendsto (fun n : ℕ => |x n| / (n : ℝ)) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => ((∑ i ∈ range N, x i) - (∑ i ∈ range ((N / k) * k), x i)) /
      (N : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let η := ε / ((k : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx η hη
  apply eventually_atTop.mp
  filter_upwards [(tendsto_completeBlockIndex hk).eventually (eventually_ge_atTop M),
    (tendsto_completeBlockIndex hk).eventually (eventually_ge_atTop 1)] with N hNM hN1
  let b := (N / k) * k
  have hbN : b ≤ N := Nat.div_mul_le_self N k
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN1.trans hbN)
  have hi (i : ℕ) (hi : i ∈ Ico b N) : |x i| ≤ η * (N : ℝ) := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have hi' : 0 < (i : ℝ) := by exact_mod_cast hN1.trans hl
    have hh := hM i (hNM.trans hl)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
    exact ((div_lt_iff₀ hi').mp hh).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu.le) hη.le)
  have hcard : (Ico b N).card ≤ k := by
    rw [Nat.card_Ico]
    have hmod : N % k + b = N := by
      simpa only [b, Nat.mul_comm (N / k) k] using Nat.mod_add_div N k
    have hlt := Nat.mod_lt N hk
    omega
  have hsum : |∑ i ∈ Ico b N, x i| ≤ (k : ℝ) * (η * (N : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ Ico b N, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Ico b N, η * (N : ℝ) := Finset.sum_le_sum hi
      _ = ((Ico b N).card : ℝ) * (η * (N : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  change dist (((∑ i ∈ range N, x i) - (∑ i ∈ range b, x i)) / (N : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, ← sum_Ico_eq_sub _ hbN, abs_div, abs_of_pos hN]
  apply (div_lt_iff₀ hN).mpr
  refine hsum.trans_lt ?_
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ hN
  dsimp [η]
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)


private theorem tendsto_completeBlockRatio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => (((N / k) * k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have hremainder : Tendsto (fun N : ℕ => ((N % k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.mod_lt N hk).le) (Nat.cast_nonneg _)
  have hratio := (tendsto_const_nhds (x := (1 : ℝ))).sub hremainder
  rw [sub_zero] at hratio
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hN
  have hadd : (((N / k) * k : ℕ) : ℝ) + ((N % k : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm (N / k) k] using Nat.div_add_mod N k)
  change 1 - ((N % k : ℕ) : ℝ) / (N : ℝ) = (((N / k) * k : ℕ) : ℝ) / (N : ℝ)
  field_simp
  linarith

/-- A fixed-block tolerance transfers to every sufficiently long prefix, with
an arbitrary positive slack, when the terminal contribution tends to zero. -/
theorem eventually_tolerance_of_block_tolerance {x : ℕ → ℝ}
    {k : ℕ} (hk : 0 < k)
    (hterminal : Tendsto (fun N : ℕ => ((∑ i ∈ range N, x i) -
      (∑ i ∈ range ((N / k) * k), x i)) / (N : ℝ)) atTop (𝓝 0))
    {target ε : ℝ}
    (hblock : ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ range (n * k), x i) / ((n * k : ℕ) : ℝ) - target| ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, |(∑ i ∈ range N, x i) / (N : ℝ) - target| < ε + δ := by
  let b (N : ℕ) := (N / k) * k
  let ratio (N : ℕ) := (b N : ℝ) / (N : ℝ)
  have hratio : Tendsto ratio atTop (𝓝 1) := tendsto_completeBlockRatio hk
  have hcorrection : Tendsto (fun N => (ratio N - 1) * target) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      (hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const target
  have hδ' : 0 < δ / 2 := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop hk.ne').eventually hblock,
    (tendsto_completeBlockIndex hk).eventually (eventually_ge_atTop 1),
    hterminal.eventually (Metric.ball_mem_nhds 0 hδ'),
    hcorrection.eventually (Metric.ball_mem_nhds 0 hδ')] with N hblockN hb htail hcorr
  have hbN : b N ≤ N := Nat.div_mul_le_self N k
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hb.trans hbN)
  have hb' : 0 < (b N : ℝ) := by exact_mod_cast (show 0 < b N from hb)
  have h0 : 0 ≤ ratio N := div_nonneg hb'.le hN.le
  have h1 : ratio N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hbN)
  let A := ∑ i ∈ range N, x i
  let B := ∑ i ∈ range (b N), x i
  let tail := (A - B) / (N : ℝ)
  let correction := (ratio N - 1) * target
  have ht : |tail| < δ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, tail, A, B, b] using htail
  have hc : |correction| < δ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, correction] using hcorr
  have he : |B / (b N : ℝ) - target| ≤ ε := hblockN
  have hm : |(B / (b N : ℝ) - target) * ratio N| ≤ ε := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans he
  have hsplit : A / (N : ℝ) - target =
      tail + (B / (b N : ℝ) - target) * ratio N + correction := by
    dsimp only [tail, correction, ratio]
    field_simp [hN.ne', hb'.ne']
    ring
  change |A / (N : ℝ) - target| < ε + δ
  rw [hsplit]
  have htri := (abs_add_le (tail + (B / (b N : ℝ) - target) * ratio N) correction).trans
    (add_le_add (abs_add_le tail ((B / (b N : ℝ) - target) * ratio N)) (le_refl _))
  linarith

/-- For a countable sequence with uniform second moments, the incomplete
final block is negligible almost surely for every positive integer size. -/
theorem ae_tendsto_terminalBlock_difference_of_uniform_secondMoment {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {M : ℝ}
    (hM : ∀ n, ∫ ω, (X n ω) ^ 2 ∂μ ≤ M)
    (hint : ∀ n, Integrable (fun ω => (X n ω) ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < k →
      Tendsto (fun N : ℕ => ((∑ i ∈ range N, X i ω) -
        (∑ i ∈ range ((N / k) * k), X i ω)) / (N : ℝ)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_abs_div_nat_of_uniform_secondMoment hM hint] with ω hω
  exact fun _ hk => tendsto_terminalBlock_difference hω hk

/-- Observe the generation filtration at the starts of successive blocks of
length `k`. Its next observation includes every variable in the current block. -/
def scheduleBlockFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m) (k : ℕ) : Filtration ℕ m where
  seq := fun b => ℱ (b * k)
  mono' := fun _ _ hij => ℱ.mono (Nat.mul_le_mul_right k hij)
  le' := fun b => ℱ.le (b * k)

/-- The per-generation average of the variables in one complete block. -/
noncomputable def scheduleBlock {Ω : Type*} (X : ℕ → Ω → ℝ) (k b : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range k, X (b * k + i) ω) / (k : ℝ)

private theorem scheduleBlock_stronglyMeasurable {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hAd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k b : ℕ) :
    StronglyMeasurable[scheduleBlockFiltration ℱ k (b + 1)] (scheduleBlock X k b) := by
  have h : StronglyMeasurable[ℱ ((b + 1) * k)] (∑ i ∈ range k, X (b * k + i)) := by
    apply Finset.stronglyMeasurable_sum
    intro i hi
    exact (hAd _).mono (ℱ.mono (by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left (Nat.succ_le_of_lt (mem_range.mp hi)) _))
  have hconst : StronglyMeasurable[ℱ ((b + 1) * k)] (fun _ : Ω => (k : ℝ)⁻¹) :=
    stronglyMeasurable_const
  change StronglyMeasurable[ℱ ((b + 1) * k)] (scheduleBlock X k b)
  convert hconst.mul h using 1
  funext ω
  simp [scheduleBlock, Finset.sum_apply, div_eq_inv_mul, Pi.mul_apply]

private theorem unconditional_step_moment_le {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) {V : ℝ}
    (hCond : ∀ j, ∀ᵐ ω ∂μ, μ[(fun u => (X j u)^2) | ℱ j] ω ≤ V) (j : ℕ) :
    (∫ ω, (X j ω)^2 ∂μ) ≤ V := by
  rw [← integral_condExp (ℱ.le j)]
  simpa using integral_mono_ae (integrable_condExp (f := fun u => (X j u)^2))
    (integrable_const V) (hCond j)

private theorem earlier_conditional_increment_bound {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hLp : ∀ j, MemLp (X j) 2 μ) {V : ℝ} (hV : 0 ≤ V)
    (hCond : ∀ j, ∀ᵐ ω ∂μ, μ[(fun u => (X j u)^2) | ℱ j] ω ≤ V)
    {i j : ℕ} (hij : i ≤ j) :
    ∀ᵐ ω ∂μ, |μ[X j | ℱ i] ω| ≤ 1 + V := by
  let square (u : Ω) := (X j u)^2
  have hsqInt : Integrable square μ := (hLp j).integrable_sq
  have hsq : ∀ᵐ ω ∂μ, μ[square | ℱ i] ω ≤ V := by
    have hmono := condExp_le_nonneg_const (m := ℱ i) hV (hCond j)
    filter_upwards [hmono, condExp_condExp_of_le (f := square) (μ := μ) (ℱ.mono hij) (ℱ.le j)]
      with ω hb heq
    exact heq ▸ hb
  have hInt : Integrable (X j) μ := (hLp j).integrable (by norm_num)
  have habs : |X j| ≤ᵐ[μ] (fun _ => 1) + square := by
    refine Eventually.of_forall ?_
    intro ω
    change |X j ω| ≤ 1 + (X j ω)^2
    cases abs_cases (X j ω) with
    | inl h => rw [h.1]; nlinarith [sq_nonneg (X j ω - 1 / 2)]
    | inr h => rw [h.1]; nlinarith [sq_nonneg (X j ω + 1 / 2)]
  have hmono := condExp_mono (m := ℱ i) hInt.abs ((integrable_const _).add hsqInt) habs
  have hadd := condExp_add (μ := μ) (integrable_const (1 : ℝ)) hsqInt (ℱ i)
  have hconst := condExp_const (μ := μ) (ℱ.le i) (1 : ℝ)
  filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i) (X j),
    hmono, hadd, hsq] with ω habs' hmono' hadd' hsq'
  have hupper : μ[(fun _ => 1) + square | ℱ i] ω ≤ 1 + V := by
    rw [hadd', Pi.add_apply, hconst]
    linarith
  exact habs'.trans (hmono'.trans hupper)

/-- Uniform conditional one-generation second moments bound every normalized
block's predictable mean, including when its lookahead crosses a switch. -/
theorem conditional_scheduleBlock_abs_le {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hLp : ∀ j, MemLp (X j) 2 μ) {V : ℝ} (hV : 0 ≤ V)
    (hCond : ∀ j, ∀ᵐ ω ∂μ, μ[(fun u => (X j u)^2) | ℱ j] ω ≤ V)
    {k : ℕ} (hk : 0 < k) (b : ℕ) :
    ∀ᵐ ω ∂μ, |μ[scheduleBlock X k b | ℱ (b * k)] ω| ≤ 1 + V := by
  let B := ℱ (b * k)
  let blockSum := ∑ i ∈ range k, X (b * k + i)
  have hshape : scheduleBlock X k b = (k : ℝ)⁻¹ • blockSum := by
    funext ω
    simp [scheduleBlock, blockSum, Finset.sum_apply, div_eq_inv_mul]
  have hlin : μ[blockSum | B] =ᵐ[μ] ∑ i ∈ range k, μ[X (b * k + i) | B] :=
    condExp_finsetSum (fun i _ => (hLp (b * k + i)).integrable (by norm_num)) B
  have hlin' := (condExp_smul (μ := μ) ((k : ℝ)⁻¹) blockSum B).trans
    (hlin.const_smul ((k : ℝ)⁻¹))
  have hbnd : ∀ᵐ ω ∂μ, ∀ i : ℕ, |μ[X (b * k + i) | B] ω| ≤ 1 + V :=
    ae_all_iff.mpr fun i => earlier_conditional_increment_bound (m := m) ℱ X hLp hV hCond
      (Nat.le_add_right (b * k) i)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [hshape]
  filter_upwards [hlin', hbnd] with ω hlinω hbndω
  rw [hlinω]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_mul, abs_inv,
    abs_of_pos hk']
  calc
    _ ≤ (k : ℝ)⁻¹ * (∑ i ∈ range k, |μ[X (b * k + i) | B] ω|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hk'.le)
    _ ≤ (k : ℝ)⁻¹ * (∑ _i ∈ range k, (1 + V)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbndω i) (inv_nonneg.mpr hk'.le)
    _ = 1 + V := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul]

private theorem scheduleBlock_average_identity (x : ℕ → ℝ) (n k : ℕ) :
    (∑ b ∈ range n, (∑ i ∈ range k, x (b * k + i)) / (k : ℝ)) / (n : ℝ) =
      (∑ i ∈ range (n * k), x i) / ((n * k : ℕ) : ℝ) := by
  have hpartition : (∑ b ∈ range n, ∑ i ∈ range k, x (b * k + i)) =
      ∑ i ∈ range (n * k), x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]
  rw [← Finset.sum_div, hpartition, div_div, Nat.cast_mul, mul_comm (k : ℝ)]

private theorem eventual_average_comparison (M R : ℕ → ℝ)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad] {C e d : ℝ}
    (he : 0 ≤ e) (hd : 0 < d)
    (hall : ∀ b, |M b - R b| ≤ C)
    (hgood : ∀ n b, b < n → ¬ bad n b → |M b - R b| ≤ e)
    (hbad : Tendsto (fun n : ℕ => (((range n).filter (bad n)).card : ℝ) / n)
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, |(∑ b ∈ range n, M b) / (n : ℝ) -
      (∑ b ∈ range n, R b) / (n : ℝ)| ≤ e + d := by
  have hsmall := ((Metric.tendsto_nhds.mp (hbad.mul_const C)) d hd).mono fun n hn => by
    simpa only [zero_mul, Real.dist_eq, sub_zero] using (le_abs_self _).trans hn.le
  filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hnSmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ b ∈ range n, |M b - R b| ≤ e + if bad n b then C else 0 := by
    intro b hb
    split_ifs with h
    · linarith [hall b]
    · simpa only [add_zero] using hgood n b (mem_range.mp hb) h
  have hsum : (∑ b ∈ range n, |M b - R b|) ≤
      (n : ℝ) * e + (((range n).filter (bad n)).card : ℝ) * C := by
    calc
      _ ≤ ∑ b ∈ range n, (e + if bad n b then C else 0) := sum_le_sum hterm
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range]
        simp only [nsmul_eq_mul]
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn']
  calc
    _ ≤ (∑ b ∈ range n, |M b - R b|) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn'.le
    _ ≤ ((n : ℝ) * e + (((range n).filter (bad n)).card : ℝ) * C) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum hn'.le
    _ = e + ((((range n).filter (bad n)).card : ℝ) / (n : ℝ)) * C := by
      field_simp
    _ ≤ e + d := add_le_add_right hnSmall _

private theorem ae_completed_average_comparison {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hAd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hLp : ∀ j, MemLp (X j) 2 μ) {V : ℝ} (hV : 0 ≤ V)
    (hCond : ∀ j, ∀ᵐ ω ∂μ, μ[(fun u => (X j u)^2) | ℱ j] ω ≤ V)
    {k : ℕ} (hk : 0 < k) (labelRate : ℕ → ℝ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    {B target e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (hdet : Tendsto (fun n : ℕ => (∑ b ∈ range n, labelRate b) / (n : ℝ)) atTop (𝓝 target))
    (hbad : Tendsto (fun n : ℕ => (((range n).filter (bad n)).card : ℝ) / n)
      atTop (𝓝 0))
    (hlabel : ∀ b, |labelRate b| ≤ B)
    (hgood : ∀ n b, b < n → ¬ bad n b → ∀ᵐ ω ∂μ,
      |μ[scheduleBlock X k b | ℱ (b * k)] ω - labelRate b| ≤ e) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ range (n * k), X i ω) / ((n * k : ℕ) : ℝ) - target| ≤ e + d := by
  let G := scheduleBlockFiltration ℱ k
  let M (b : ℕ) := μ[scheduleBlock X k b | G b]
  have hMoment (b : ℕ) : MemLp (scheduleBlock X k b) 2 μ ∧
      (∫ ω, (scheduleBlock X k b ω)^2 ∂μ) ≤ V := by
    have hk' : (range k).Nonempty := ⟨0, mem_range.mpr hk⟩
    change MemLp (fun ω => (∑ i ∈ range k, X (b * k + i) ω) / (k : ℝ)) 2 μ ∧
      (∫ ω, ((∑ i ∈ range k, X (b * k + i) ω) / (k : ℝ))^2 ∂μ) ≤ V
    simpa only [card_range] using
      normalized_block_second_moment (range k) hk' (fun i => X (b * k + i))
        (fun i _ => hLp (b * k + i)) (fun i _ =>
          unconditional_step_moment_le ℱ X hCond (b * k + i))
  have hNoise := conditional_block_strong_law G (scheduleBlock X k)
    (scheduleBlock_stronglyMeasurable ℱ X hAd k) (fun b => (hMoment b).1)
    hV (fun b => (hMoment b).2)
  have hCondAll : ∀ᵐ ω ∂μ, ∀ b, |M b ω - labelRate b| ≤ 1 + V + B := by
    apply ae_all_iff.mpr
    intro b
    filter_upwards [conditional_scheduleBlock_abs_le ℱ X hLp hV hCond hk b] with ω hω
    exact (abs_sub_le (M b ω) (0 : ℝ) (labelRate b)).trans (by
      simp only [sub_zero, zero_sub, abs_neg]
      exact add_le_add hω (hlabel b))
  have hGoodAll : ∀ᵐ ω ∂μ, ∀ n b, b < n → ¬ bad n b →
      |M b ω - labelRate b| ≤ e := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro b
    by_cases hb : b < n
    · by_cases hexc : bad n b
      · exact Eventually.of_forall fun _ _ h => (h hexc).elim
      · filter_upwards [hgood n b hb hexc] with ω hω
        exact fun _ _ => hω
    · exact Eventually.of_forall fun _ h _ => (hb h).elim
  have hDetClose := (Metric.tendsto_nhds.mp hdet) (d / 3) (by positivity)
  filter_upwards [hNoise, hCondAll, hGoodAll] with ω hN hA hG
  have hMeanClose := eventual_average_comparison (fun b => M b ω) labelRate bad
    he (show 0 < d/3 by positivity) hA hG hbad
  have hNoiseClose := (Metric.tendsto_nhds.mp hN) (d / 3) (by positivity)
  filter_upwards [hMeanClose, hNoiseClose, hDetClose] with n hM hN' hD
  let actual := (∑ b ∈ range n, scheduleBlock X k b ω) / (n : ℝ)
  let predictable := (∑ b ∈ range n, M b ω) / (n : ℝ)
  let deterministic := (∑ b ∈ range n, labelRate b) / (n : ℝ)
  have hactual : actual = (∑ i ∈ range (n * k), X i ω) / ((n * k : ℕ) : ℝ) :=
    scheduleBlock_average_identity (fun i => X i ω) n k
  have hcloseN : |actual - predictable| < d / 3 := by
    rw [Real.dist_eq, sub_zero] at hN'
    dsimp [actual, predictable]
    rwa [← sub_div, ← sum_sub_distrib]
  have hcloseD : |deterministic - target| < d / 3 := by
    simpa only [Real.dist_eq] using hD
  rw [← hactual]
  calc
    _ ≤ |actual - predictable| + |predictable - target| := abs_sub_le _ _ _
    _ ≤ |actual - predictable| + (|predictable - deterministic| + |deterministic - target|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ e + d := by
      change |predictable - deterministic| ≤ e + d / 3 at hM
      linarith

/-- The square-epoch schedule realizes the mixed rate almost surely if each
long monochromatic lookahead has the corresponding normalized conditional
mean. Uniform conditional one-step second moments control switches and the
unfinished block. The same theorem applies to information and log-width. -/
theorem ae_schedule_rate_of_conditional_block_means {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hAd : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hLp : ∀ j, MemLp (X j) 2 μ) {V : ℝ} (hV : 0 ≤ V)
    (hCond : ∀ j, ∀ᵐ ω ∂μ, μ[(fun u => (X j u)^2) | ℱ j] ω ≤ V)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (low high : ℝ)
    (hApprox : ∀ e > 0, ∃ k > 0, ∃ m : ℕ, ∀ b : ℕ,
      (∀ i < m + k, highLabel p (b * k + i) ↔ highLabel p (b * k)) →
      ∀ᵐ ω ∂μ, |μ[scheduleBlock X k b | ℱ (b * k)] ω -
        (if highLabel p (b * k) then high else low)| ≤ e) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ range N, X i ω) / (N : ℝ))
      atTop (𝓝 (mix p low high)) := by
  let tol (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have htolerance (j : ℕ) : 0 < tol j := by dsimp [tol]; positivity
  have htail := ae_tendsto_terminalBlock_difference_of_uniform_secondMoment
    (unconditional_step_moment_le ℱ X hCond) (fun j => (hLp j).integrable_sq)
  have hEach (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      |(∑ i ∈ range N, X i ω) / (N : ℝ) - mix p low high| < tol j + tol j + tol j := by
    obtain ⟨k, hk, m, happrox⟩ := hApprox (tol j) (htolerance j)
    let R (b : ℕ) := if highLabel p (b * k) then high else low
    let bad (n b : ℕ) := b * k ∈ transitionStarts p (n * k) (m + k)
    have hdet := block_label_rate hp₀ hp₁ hk low high
    have hbad := block_transition_density p hk (m + k)
    have hlabel (b : ℕ) : |R b| ≤ |high| + |low| := by
      dsimp [R]
      split_ifs <;> linarith [abs_nonneg low, abs_nonneg high]
    have hgood (n b : ℕ) (hb : b < n) (hexc : ¬ bad n b) :
        ∀ᵐ ω ∂μ, |μ[scheduleBlock X k b | ℱ (b * k)] ω - R b| ≤ tol j := by
      apply happrox b
      intro i hi
      exact no_switch_in_window p (Nat.mul_le_mul_right k hb.le) hexc
        (Nat.le_add_right _ _) (Nat.add_le_add_left hi.le _)
    have hcomparison := ae_completed_average_comparison ℱ X hAd hLp hV hCond hk R bad
      (htolerance j).le (htolerance j) hdet hbad hlabel hgood
    filter_upwards [hcomparison, htail] with ω hω ht
    exact eventually_tolerance_of_block_tolerance hk (ht k hk) hω (htolerance j)
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt ((3 : ℝ) / ε)
  have hsmall : tol j + tol j + tol j < ε := by
    dsimp [tol]
    rw [show 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) =
      3 / ((j : ℝ) + 1) by ring]
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have h := (div_lt_iff₀ hε).mp hj
      linarith)
  filter_upwards [hω j] with N hN
  simpa only [Real.dist_eq] using hN.trans hsmall

end ABG4
