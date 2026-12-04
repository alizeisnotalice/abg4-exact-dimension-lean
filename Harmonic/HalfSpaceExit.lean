module

public import Harmonic.EuclideanWiener
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Brownian exit from a coordinate half-space

On a deterministic grid with rapidly increasing gaps, the previous value eventually has
magnitude less than one standard deviation of the next increment. Infinitely many of the
independent next increments are at most minus two standard deviations. This forces a scalar
Wiener path to visit every lower half-line and gives finiteness of Euclidean exit from any
domain bounded below in one coordinate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

@[expose] public section

namespace Harmonic

noncomputable section

private def sampleTime : ℕ → ℝ≥0
  | 0 => 1
  | n + 1 => sampleTime n + (4 : ℝ≥0) ^ n * sampleTime n

private def incrementVariance (n : ℕ) : ℝ≥0 :=
  (4 : ℝ≥0) ^ n * sampleTime n

private lemma sampleTime_mono : Monotone sampleTime := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_add_right le_rfl

private lemma one_le_sampleTime (n : ℕ) : 1 ≤ sampleTime n :=
  sampleTime_mono (Nat.zero_le n)

private lemma sampleTime_pos (n : ℕ) : 0 < sampleTime n :=
  zero_lt_one.trans_le (one_le_sampleTime n)

private lemma incrementVariance_pos (n : ℕ) : 0 < incrementVariance n :=
  mul_pos (pow_pos (by norm_num) _) (sampleTime_pos n)

private lemma nndist_sampleTime (n : ℕ) :
    nndist (sampleTime (n + 1) : ℝ) (sampleTime n : ℝ) = incrementVariance n := by
  apply NNReal.coe_injective
  rw [coe_nndist, Real.dist_eq, abs_of_nonneg]
  · simp [sampleTime, incrementVariance]
  · exact sub_nonneg.2 (by exact_mod_cast sampleTime_mono (Nat.le_succ n))

private def stdDev (n : ℕ) : ℝ := √(incrementVariance n : ℝ)

private lemma stdDev_pos (n : ℕ) : 0 < stdDev n :=
  Real.sqrt_pos.2 (by exact_mod_cast incrementVariance_pos n)

private lemma stdDev_sq (n : ℕ) : stdDev n ^ 2 = (incrementVariance n : ℝ) :=
  Real.sq_sqrt (incrementVariance n).coe_nonneg

private def normIncrement (n : ℕ) (γ : Path ℝ) : ℝ :=
  (stdDev n)⁻¹ * (γ (sampleTime (n + 1)) - γ (sampleTime n))

private lemma normIncrement_measurable (n : ℕ) : Measurable (normIncrement n) :=
  measurable_const.mul ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))

private lemma normIncrement_hasLaw (n : ℕ) :
    HasLaw (normIncrement n) (gaussianReal 0 1) wienerMeasure := by
  have h := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_sub (sampleTime (n + 1)) (sampleTime n)
  change HasLaw _ (gaussianReal 0
    (nndist (sampleTime (n + 1) : ℝ) (sampleTime n : ℝ))) wienerMeasure at h
  rw [nndist_sampleTime n] at h
  have h' := gaussianReal_const_mul h ((stdDev n)⁻¹)
  have hvar : (NNReal.mk ((stdDev n)⁻¹ ^ 2) (sq_nonneg _) * incrementVariance n) = 1 := by
    apply NNReal.coe_injective
    push_cast
    rw [inv_pow, stdDev_sq, inv_mul_cancel₀]
    exact_mod_cast (incrementVariance_pos n).ne'
  rw [mul_zero, hvar] at h'
  exact h'

private lemma normIncrement_indep : iIndepFun normIncrement wienerMeasure := by
  exact (isBrownianReal_wiener.toIsPreBrownianReal.hasIndepIncrements.nat sampleTime_mono).comp
    (fun n x => (stdDev n)⁻¹ * x) (fun _ => measurable_const.mul measurable_id)

private def negativeStep (n : ℕ) : Set (Path ℝ) :=
  normIncrement n ⁻¹' Iic (-2)

private lemma negativeStep_measurable (n : ℕ) : MeasurableSet (negativeStep n) :=
  (normIncrement_measurable n) measurableSet_Iic

private lemma negativeStep_indep : iIndepSet negativeStep wienerMeasure := by
  apply (iIndepSet_iff_meas_biInter negativeStep_measurable).2
  intro I
  exact normIncrement_indep.measure_inter_preimage_eq_mul I
    (sets := fun _ => Iic (-2)) (fun _ _ => measurableSet_Iic)

private lemma standardGaussian_negativeTail_ne_zero : gaussianReal 0 1 (Iic (-2)) ≠ 0 := by
  intro h
  have hv := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h
  rw [Real.volume_Iic] at hv
  exact ENNReal.top_ne_zero hv

private lemma negativeSteps_frequently :
    ∀ᵐ γ ∂wienerMeasure, ∃ᶠ n : ℕ in atTop, γ ∈ negativeStep n := by
  have hm (n : ℕ) : wienerMeasure (negativeStep n) = gaussianReal 0 1 (Iic (-2)) := by
    rw [negativeStep, ← Measure.map_apply (normIncrement_measurable n) measurableSet_Iic,
      (normIncrement_hasLaw n).map_eq]
  have hsum : (∑' n, wienerMeasure (negativeStep n)) = ∞ := by
    simp_rw [hm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero standardGaussian_negativeTail_ne_zero
  have hμ : wienerMeasure (limsup negativeStep atTop) = 1 :=
    measure_limsup_eq_one negativeStep_measurable negativeStep_indep hsum
  have hmeas : MeasurableSet (limsup negativeStep atTop) :=
    MeasurableSet.measurableSet_limsup negativeStep_measurable
  have hae := (ae_mem_iff_measure_eq hmeas.nullMeasurableSet).2 (hμ.trans measure_univ.symm)
  simpa only [mem_limsup_iff_frequently_mem] using hae

private def largePrevious (n : ℕ) : Set (Path ℝ) :=
  {γ | stdDev n ≤ |γ (sampleTime n)|}

private lemma measure_largePrevious_le (n : ℕ) :
    wienerMeasure (largePrevious n) ≤ (1 / 4 : ℝ≥0∞) ^ n := by
  let B (γ : Path ℝ) := γ (sampleTime n)
  have hlaw := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval (sampleTime n)
  have hm : MemLp B 2 wienerMeasure := hlaw.hasGaussianLaw.memLp_two
  have hmean : wienerMeasure[B] = 0 :=
    isBrownianReal_wiener.toIsPreBrownianReal.integral_eval (sampleTime n)
  have hvar : Var[B; wienerMeasure] = (sampleTime n : ℝ) := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  have h := meas_ge_le_variance_div_sq hm (stdDev_pos n)
  rw [hmean, hvar, stdDev_sq] at h
  have hratio : (sampleTime n : ℝ) / (incrementVariance n : ℝ) = (1 / 4 : ℝ) ^ n := by
    simp only [incrementVariance, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, div_pow, one_pow]
    field_simp [(show (sampleTime n : ℝ) ≠ 0 by exact_mod_cast (sampleTime_pos n).ne')]
  rw [hratio, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  simpa [largePrevious, B] using h

private lemma previous_eventually_small :
    ∀ᵐ γ ∂wienerMeasure, ∀ᶠ n in atTop, |γ (sampleTime n)| < stdDev n := by
  have hsum : (∑' n, wienerMeasure (largePrevious n)) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_geometric_lt_top.mpr (by norm_num)).ne
      (tsum_le_tsum measure_largePrevious_le)
  have h := ae_eventually_notMem hsum
  simpa [largePrevious, not_le] using h

private lemma eventually_large_stdDev (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, |a| ≤ stdDev n := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num)
  filter_upwards [hpow.eventually_ge_atTop (|a| ^ 2)] with n hn
  have hd : (4 : ℝ) ^ n ≤ (incrementVariance n : ℝ) := by
    have ht : (1 : ℝ) ≤ (sampleTime n : ℝ) := by exact_mod_cast one_le_sampleTime n
    simpa [incrementVariance] using mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (4 : ℝ) ^ n by positivity)
  exact Real.le_sqrt (abs_nonneg _) (incrementVariance n).coe_nonneg |>.2 (hn.trans hd)

private lemma wiener_ae_hits_lower_level_grid (a : ℝ) :
    ∀ᵐ γ ∂wienerMeasure, ∃ n : ℕ, γ (sampleTime n) ≤ a := by
  filter_upwards [negativeSteps_frequently, previous_eventually_small] with γ hneg hprev
  obtain ⟨n, (hn : γ ∈ negativeStep n), hp, ha⟩ :=
    (hneg.and_eventually (hprev.and (eventually_large_stdDev a))).exists
  refine ⟨n + 1, ?_⟩
  have hm : normIncrement n γ ≤ -2 := hn
  have hinc := (div_le_iff₀ (stdDev_pos n)).1 (by
    simpa [normIncrement, div_eq_mul_inv, mul_comm] using hm :
    (γ (sampleTime (n + 1)) - γ (sampleTime n)) / stdDev n ≤ -2)
  linarith [le_abs_self (γ (sampleTime n)), neg_abs_le a]


/-- Almost every scalar Wiener path visits any prescribed lower half-line. -/
theorem wiener_ae_hits_lower_level (a : ℝ) :
    ∀ᵐ γ ∂wienerMeasure, ∃ t : ℝ≥0, γ t ≤ a :=
  (wiener_ae_hits_lower_level_grid a).mono fun _ ⟨n, hn⟩ => ⟨sampleTime n, hn⟩

/-- Almost every Euclidean Wiener path crosses strictly below any prescribed coordinate level. -/
theorem euclideanWiener_ae_hits_lower_coordinate {n : ℕ} (pole : Ambient n) (i : Fin n) (a : ℝ) :
    ∀ᵐ γ ∂euclideanWiener n pole, ∃ t : Time, (γ t).ofLp i < a := by
  have hp : ∀ᵐ paths ∂coordinateWiener n, ∃ j : ℕ,
      paths i (sampleTime j) ≤ a - pole.ofLp i - 1 := by
    rw [coordinateWiener_eq_pi]
    exact (measurePreserving_eval (μ := fun _ : Fin n => wienerMeasure) i).quasiMeasurePreserving.ae
      (wiener_ae_hits_lower_level_grid _)
  have hmeas : MeasurableSet {γ : Path (Ambient n) |
      ∃ j : ℕ, (γ (sampleTime j)).ofLp i < a} := by
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => measurableSet_lt ?_ measurable_const
    have hc : Continuous (fun f : Fin n → ℝ => f i) := continuous_apply i
    exact (hc.comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      (ContinuousMap.measurable_eval (Y := Ambient n) (sampleTime j))
  have hgrid : ∀ᵐ γ ∂euclideanWiener n pole, ∃ j : ℕ, (γ (sampleTime j)).ofLp i < a := by
    rw [euclideanWiener_eq_map]
    apply (ae_map_iff (measurable_assemblePaths pole).aemeasurable hmeas).2
    filter_upwards [hp] with paths hpaths
    obtain ⟨j, hj⟩ := hpaths
    refine ⟨j, ?_⟩
    rw [assemblePaths_coordinate]
    linarith
  exact hgrid.mono fun _ ⟨j, hj⟩ => ⟨sampleTime j, hj⟩

/-- Brownian exit is almost surely finite when the domain is bounded below in one coordinate. -/
theorem euclideanWiener_ae_finiteExit_of_lower_coordinate_bound
    {n : ℕ} (pole : Ambient n) (i : Fin n) {domain : Set (Ambient n)}
    {a : ℝ} (hbound : ∀ x ∈ domain, a ≤ x.ofLp i) :
    ∀ᵐ γ ∂euclideanWiener n pole, exitTime domain γ ≠ ⊤ := by
  filter_upwards [euclideanWiener_ae_hits_lower_coordinate pole i a] with γ hγ
  obtain ⟨t, ht⟩ := hγ
  apply (exitTime_ne_top_iff domain γ).2
  exact ⟨t, fun h => (not_lt_of_ge (hbound _ h)) ht⟩

end

end Harmonic
