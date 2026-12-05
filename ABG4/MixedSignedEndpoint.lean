module

public import ABG4.MixedHighEntropyTransfer
public import ABG4.MixedHomogeneousEndpoint
public import ABG4.PhysicalMixedAgeRenewal
public import ABG4.ActualStageEntropyBalance

@[expose] public section

namespace ABG4.MixedSignedEndpoint

open Filter Finset Harmonic MeasureTheory MixedHighLocalDimension MixedHomogeneousCoding
open MixedHomogeneousEndpoint MixedHighStageArea MixedHighStageEntropy MixedHighEntropyTransfer
open OrganizedSites PhysicalMixedAgeRenewal PhysicalMixedLongWidth PhysicalMixedPreGroup
open PhysicalMixedLayout RoundedGenerator Set SixFaces
open ActualStageEntropyBalance
open scoped ENNReal NNReal Topology

noncomputable section

/-- Certified per-unit-core entropy decrement. -/
def coreRate : ℝ := ((Certificate.periodGain-Certificate.errorCap/Certificate.aMin : ℚ) : ℝ)

/-- Physical estimates on the actual pure high aperture. The decreases
control the core masses from some width onward. The stage inequality
allows a bounded total contribution from the initial widths. -/
structure HighSiteEstimates {t : Ambient 2 → ℝ} (B : GeneratorBounds t) where
  groupCore : ℕ → ℝ≥0∞
  actualCore : ℕ → ℝ≥0∞
  group_finite : ∀ k, groupCore k ≠ ⊤
  actual_finite : ∀ k, actualCore k ≠ ⊤
  decrease : ℕ → ℝ
  group_decrease : ∀ᶠ k in atTop, coreRate * (groupCore k).toReal ≤ decrease k
  actual_decrease : ∀ᶠ k in atTop, coreRate * (actualCore k).toReal ≤ decrease k
  finite_age : ∀ᶠ k in atTop,
    (∑ j ∈ range 8192, horizontalRootMeasure (mixedGraft B 1)
      (actualMixedWidthLag B 1 k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B 1 k
  stage_allowance : ℝ := 0
  stage_entropy : ∀ᶠ m in atTop, ∃ f : Ambient 3 → ℝ,
    stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
    Integrable f (stageSurfaceMeasure B m) ∧
    Integrable (fun z => f z*Real.log (f z)) (stageSurfaceMeasure B m) ∧
    (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
    (∫ z, f z*Real.log (f z) ∂stageSurfaceMeasure B m) ≤
      stage_allowance - ∑ k ∈ range m, decrease k

/-- Whole-plane site decreases supply the signed stage entropy used by the
calibration. The same sums over literal sites enter the two age estimates. -/
def HighSiteEstimates.of_serial_sites {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (F : SiteDensities B) (d : ℕ → ℝ) (groupCore actualCore : ℕ → ℝ≥0∞)
    (hGroupFin : ∀ k, groupCore k ≠ ⊤) (hActualFin : ∀ k, actualCore k ≠ ⊤)
    (hShared : ∀ n, IntegrableOn (sharedChange B F n) (sharedSurface B n) (μHE[2]))
    (hSite : ∀ n, actualSiteIncrement B F n ≤ -d n)
    (hG : ∀ᶠ k in atTop, coreRate*(groupCore k).toReal ≤ widthDecrease t d k)
    (hA : ∀ᶠ k in atTop, coreRate*(actualCore k).toReal ≤ widthDecrease t d k)
    (hAge : ∀ᶠ k in atTop,
      (∑ j ∈ range 8192, horizontalRootMeasure (mixedGraft B 1)
        (actualMixedWidthLag B 1 k j)) ≤
        ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
        ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
        8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B 1 k) :
    HighSiteEstimates B where
  groupCore := groupCore
  actualCore := actualCore
  group_finite := hGroupFin
  actual_finite := hActualFin
  decrease := widthDecrease t d
  group_decrease := hG
  actual_decrease := hA
  finite_age := hAge
  stage_allowance := 0
  stage_entropy := Eventually.of_forall fun m => by
    simpa only [zero_sub] using actual_stage_entropy_of_signed_sites B F d hShared hSite m

theorem coreRate_pos : 0 < coreRate := by
  unfold coreRate
  exact_mod_cast (show (0 : ℚ) < Certificate.periodGain-Certificate.errorCap/Certificate.aMin by
    decide +kernel)

private theorem groupAge_pos : 0 < (Certificate.groupAge : ℝ) := by
  exact_mod_cast (show (0 : ℚ) < Certificate.groupAge by decide +kernel)

private theorem actualAge_nonneg : 0 ≤ (Certificate.actualAge : ℝ) := by
  exact_mod_cast (show (0 : ℚ) ≤ Certificate.actualAge by decide +kernel)

private theorem age_sum_pos : 0 < (Certificate.groupAge : ℝ)+(Certificate.actualAge : ℝ) := by
  exact_mod_cast (show (0 : ℚ) < Certificate.groupAge+Certificate.actualAge by decide +kernel)

private theorem core_mean_le_decrease {M : ℝ≥0∞} (C : ℕ → ℝ≥0∞) (e : ℕ → ℝ)
    (he : ∀ k, coreRate*(C k).toReal ≤ e k) (N : ℕ) :
    coreRate*normalizedMassMean M C N ≤ ((N : ℝ)⁻¹ * ∑ k ∈ range N, e k)/M.toReal := by
  have h := sum_le_sum (s := range N) fun k _ => he k
  rw [← mul_sum] at h
  unfold normalizedMassMean
  have hMean := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show 0 ≤ (N : ℝ)⁻¹ by positivity))
    (show 0 ≤ M.toReal from ENNReal.toReal_nonneg)
  convert hMean using 1
  ring

private theorem sum_difference_after_initial_widths (D E : ℕ → ℝ) {K N : ℕ}
    (hAgree : ∀ k ≥ K, D k = E k) (hN : K ≤ N) :
    (∑ k ∈ range N, D k) - (∑ k ∈ range N, E k) =
      ∑ k ∈ range K, (D k-E k) := by
  rw [← sum_sub_distrib]
  conv_lhs => rw [← Nat.add_sub_of_le hN, sum_range_add]
  have hZero : (∑ k ∈ range (N-K), (D (K+k)-E (K+k))) = 0 := by
    apply sum_eq_zero
    intro k _
    rw [hAgree (K+k) (Nat.le_add_right K k), sub_self]
  rw [hZero, add_zero]

/-- The Brownian age budget together with the signed trace inequalities
forces the literal high ergodic law above the exact mixed target. -/
theorem high_surplus_of_site_estimates {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (H : HighSiteEstimates B) {h χ : ℝ} (h₀ : 0 ≤ h) (hχ : 0 < χ)
    (hDim : ∀ᵐ z ∂physicalRootProbability (mixedGraft B 1),
      Tendsto (localDimensionQuotient (physicalRootProbability (mixedGraft B 1)) z)
        (𝓝[>] 0) (𝓝 (h/χ))) :
    (2+21667200125/953884995657993)*χ < h := by
  let G := mixedGraft B 1
  let M := horizontalRootMeasure G univ
  have hMFin : M ≠ ⊤ := measure_ne_top _ _
  let d : ℝ≥0 := ⟨h/χ, div_nonneg h₀ hχ.le⟩
  have hM : 0 < M.toReal := ENNReal.toReal_pos
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B 1).1
      (mixedGraft_topology B 1).2.2.2.1).ne' hMFin
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((H.group_decrease.and H.actual_decrease).and H.finite_age)
  let c : ℝ := (8192*M.toReal)/(Certificate.groupAge : ℝ)
  let Cg (k : ℕ) : ℝ≥0∞ := if K ≤ k then H.groupCore k else ENNReal.ofReal c
  let Ca (k : ℕ) : ℝ≥0∞ := if K ≤ k then H.actualCore k else 0
  let D (k : ℕ) : ℝ := if K ≤ k then H.decrease k else coreRate*c
  let E (N : ℕ) := ((N : ℝ)⁻¹*∑ k ∈ range N, D k)/M.toReal
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) hM.le) groupAge_pos.le
  have hCgFin (k : ℕ) : Cg k ≠ ⊤ := by
    by_cases hk : K ≤ k <;> simp [Cg,hk,H.group_finite]
  have hCaFin (k : ℕ) : Ca k ≠ ⊤ := by
    by_cases hk : K ≤ k <;> simp [Ca,hk,H.actual_finite]
  have hCgD (k : ℕ) : coreRate*(Cg k).toReal ≤ D k := by
    by_cases hk : K ≤ k
    · simpa only [Cg,D,ite_eq_left hk] using (hK k hk).1.1
    · simp only [Cg,D,ite_eq_right hk,ENNReal.toReal_ofReal hc,le_refl]
  have hCaD (k : ℕ) : coreRate*(Ca k).toReal ≤ D k := by
    by_cases hk : K ≤ k
    · simpa only [Ca,D,ite_eq_left hk] using (hK k hk).1.2
    · simpa only [Ca,D,ite_eq_right hk,ENNReal.toReal_zero,mul_zero] using mul_nonneg coreRate_pos.le hc
  have hCgMass : ENNReal.ofReal (Certificate.groupAge : ℝ)*ENNReal.ofReal c = 8192*M := by
    rw [← ENNReal.ofReal_mul groupAge_pos.le]
    rw [show (Certificate.groupAge : ℝ)*c = 8192*M.toReal by
      dsimp only [c]
      rw [mul_comm, div_mul_cancel₀ _ groupAge_pos.ne']]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8192), ENNReal.ofReal_toReal hMFin]
    norm_num
  have hShort (k : ℕ) :
      (∑ j ∈ range 8192, horizontalRootMeasure G (actualMixedWidthLag B 1 k j)) ≤
        ENNReal.ofReal (Certificate.groupAge : ℝ)*Cg k +
        ENNReal.ofReal (Certificate.actualAge : ℝ)*Ca k +
        8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B 1 k := by
    by_cases hk : K ≤ k
    · simpa only [Cg,Ca,ite_eq_left hk] using (hK k hk).2
    · simp only [Cg,Ca,ite_eq_right hk,hCgMass,mul_zero,add_zero]
      calc
        _ ≤ ∑ _j ∈ range 8192, M := sum_le_sum fun _ _ => measure_mono (Set.subset_univ _)
        _ = 8192*M := by simp [nsmul_eq_mul]
        _ ≤ _ := le_self_add
  let offset := H.stage_allowance + ∑ k ∈ range K, (D k-H.decrease k)
  let EStage (N : ℕ) := E N - offset/(M.toReal*(N : ℝ))
  have hStage : ∀ᶠ m in atTop, ∃ f : Ambient 3 → ℝ,
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      Integrable (fun z => f z*Real.log (f z)) (stageSurfaceMeasure B m) ∧
      (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
      (∫ z, f z*Real.log (f z) ∂stageSurfaceMeasure B m) ≤ -(M.toReal*(m : ℝ)*EStage m) := by
    filter_upwards [H.stage_entropy, eventually_gt_atTop (0 : ℕ), eventually_ge_atTop K] with m hm hm' hKm
    have hCast : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm').ne'
    have hInitial := sum_difference_after_initial_widths D H.decrease
      (fun k hk => ite_eq_left hk) hKm
    have hScale : M.toReal*(m : ℝ)*EStage m = (∑ k ∈ range m, D k)-offset := by
      dsimp only [EStage,E]
      field_simp [hM.ne',hCast]
    have hStageEq : M.toReal*(m : ℝ)*EStage m = (∑ k ∈ range m, H.decrease k)-H.stage_allowance := by
      rw [hScale]
      dsimp only [offset]
      linarith only [hInitial]
    rwa [hStageEq, neg_sub]
  have hErr : Tendsto (fun N : ℕ => offset/(M.toReal*(N : ℝ))) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hM)).const_mul offset
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using hh
  have hPhysical (x : ℝ) (hx : ∀ᶠ N in atTop, x ≤ E N) :
      x ≤ (h/χ-2)*Real.log 8 := by
    by_contra! hx'
    obtain ⟨y,hy,hyx⟩ := exists_between hx'
    apply hy.not_ge
    apply actual_stage_decrement_le_high_dimension B (d := d) hDim EStage hStage y
    filter_upwards [hx,hErr.eventually_lt_const (sub_pos.mpr hyx)] with N hN hSmall
    dsimp only [EStage]
    linarith
  have hBudget := actual_mixed_normalized_age_budget B 1 Cg Ca hCgFin
    hCaFin groupAge_pos.le actualAge_nonneg hShort
  have hAge := age_transfer coreRate_pos groupAge_pos.le actualAge_nonneg age_sum_pos
    (tendsto_actual_incoming_mean B 1) hBudget
    (Eventually.of_forall (core_mean_le_decrease Cg D hCgD))
    (Eventually.of_forall (core_mean_le_decrease Ca D hCaD)) hPhysical
  have hLog : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have hR : 32766/32767 < (1 : ℝ)-8192*(Certificate.theta : ℝ)-(Certificate.tail : ℝ) := by
    have hLoss : 8192*(Certificate.theta : ℝ)+(Certificate.tail : ℝ) < 1/32767 := by
      have h := (Rat.cast_lt (K := ℝ)).mpr Certificate.age_and_loss_bounds.2.2.2.2
      push_cast at h
      exact h
    linarith
  have hAgeCap : (Certificate.groupAge : ℝ)+(Certificate.actualAge : ℝ) ≤ 74664/1000 := by
    have h := Certificate.age_and_loss_bounds.2.2.2.1.le
    rw [Certificate.ageCap] at h
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hc
    exact hc
  have hCore : 3549/1000000-(4/1000000)/(9/50) ≤ coreRate := by
    norm_num [coreRate, Certificate.periodGain, Certificate.errorCap, Certificate.aMin]
  have hBridge : (1-8192*(Certificate.theta : ℝ)-(Certificate.tail : ℝ))*coreRate /
      (((Certificate.groupAge : ℝ)+(Certificate.actualAge : ℝ))*Real.log 8) ≤ h/χ-2 := by
    rw [div_mul_eq_div_div]
    exact (div_le_iff₀ hLog).2 hAge
  have hSurplus := homogeneous_surplus hR hCore age_sum_pos hAgeCap hLog
    log_eight_upper.le hχ hBridge
  simpa only [endpoint, show (Certificate.gain : ℝ) = (21667200125:ℝ)/953884995657993 by
    norm_num [Certificate.gain]] using hSurplus

/-- Only the literal generator bounds and the physical site estimates are
required for the calibrated exact dimension of a bounded Euclidean domain. -/
theorem actual_exact_dimension_of_site_estimates {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (H : HighSiteEstimates B) :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨ν,hν,hErg,hFrom,hTo,hWidth,hEntropy,h₀,hχ,hDim⟩ := actual_pure_high_localDimension B
  have : IsProbabilityMeasure ν := hν
  have hSurplus := high_surplus_of_site_estimates B H h₀ hχ hDim
  obtain ⟨χ₀,_,hOut⟩ :=
    actual_mixed_endpoint_from_high_stationary_surplus B ν hErg hTo hFrom hEntropy hWidth hSurplus
  exact ⟨_,hOut⟩

end
end ABG4.MixedSignedEndpoint
