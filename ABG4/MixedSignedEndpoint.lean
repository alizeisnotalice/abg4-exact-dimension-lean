module

public import ABG4.MixedHighEntropyTransfer
public import ABG4.MixedHomogeneousEndpoint
public import ABG4.PhysicalMixedAgeRenewal

@[expose] public section

namespace ABG4.MixedSignedEndpoint

open Filter Finset Harmonic MeasureTheory MixedHighLocalDimension MixedHomogeneousCoding
open MixedHomogeneousEndpoint MixedHighStageArea MixedHighStageEntropy MixedHighEntropyTransfer
open OrganizedSites PhysicalMixedAgeRenewal PhysicalMixedLongWidth PhysicalMixedPreGroup
open PhysicalMixedLayout RoundedGenerator Set SixFaces
open scoped ENNReal NNReal Topology

noncomputable section

/-- Certified per-unit-core entropy decrement. -/
def coreRate : ℝ := ((Certificate.periodGain-Certificate.errorCap/Certificate.aMin : ℚ) : ℝ)

/-- The unproved physical inputs, expressed on the actual pure high
aperture, with the same signed decreases in the age and stage estimates. -/
structure HighSiteEstimates {t : Ambient 2 → ℝ} (B : GeneratorBounds t) where
  groupCore : ℕ → ℝ≥0∞
  actualCore : ℕ → ℝ≥0∞
  group_finite : ∀ k, groupCore k ≠ ⊤
  actual_finite : ∀ k, actualCore k ≠ ⊤
  decrease : ℕ → ℝ
  group_decrease : ∀ k, coreRate * (groupCore k).toReal ≤ decrease k
  actual_decrease : ∀ k, coreRate * (actualCore k).toReal ≤ decrease k
  finite_age : ∀ k,
    (∑ j ∈ range 8192, horizontalRootMeasure (mixedGraft B 1)
      (actualMixedWidthLag B 1 k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B 1 k
  stage_entropy : ∀ᶠ m in atTop, ∃ f : Ambient 3 → ℝ,
    stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
    Integrable f (stageSurfaceMeasure B m) ∧
    Integrable (fun z => f z*Real.log (f z)) (stageSurfaceMeasure B m) ∧
    (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
    (∫ z, f z*Real.log (f z) ∂stageSurfaceMeasure B m) ≤ -(∑ k ∈ range m, decrease k)

private theorem coreRate_pos : 0 < coreRate := by
  unfold coreRate
  exact_mod_cast (show (0 : ℚ) < Certificate.periodGain-Certificate.errorCap/Certificate.aMin by
    decide +kernel)

private theorem groupAge_nonneg : 0 ≤ (Certificate.groupAge : ℝ) := by
  exact_mod_cast (show (0 : ℚ) ≤ Certificate.groupAge by decide +kernel)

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
  let E (N : ℕ) := ((N : ℝ)⁻¹*∑ k ∈ range N, H.decrease k)/M.toReal
  let d : ℝ≥0 := ⟨h/χ, div_nonneg h₀ hχ.le⟩
  have hM : 0 < M.toReal := ENNReal.toReal_pos
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B 1).1
      (mixedGraft_topology B 1).2.2.2.1).ne' (measure_ne_top _ _)
  have hStage : ∀ᶠ m in atTop, ∃ f : Ambient 3 → ℝ,
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      Integrable (fun z => f z*Real.log (f z)) (stageSurfaceMeasure B m) ∧
      (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
      (∫ z, f z*Real.log (f z) ∂stageSurfaceMeasure B m) ≤ -(M.toReal*(m : ℝ)*E m) := by
    filter_upwards [H.stage_entropy, eventually_gt_atTop (0 : ℕ)] with m hm hm'
    have hCast : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm').ne'
    suffices M.toReal*(m : ℝ)*E m = ∑ k ∈ range m, H.decrease k by rwa [this]
    dsimp only [E]
    field_simp [hM.ne',hCast]
  have hPhysical (x : ℝ) (hx : ∀ᶠ N in atTop, x ≤ E N) :
      x ≤ (h/χ-2)*Real.log 8 :=
    actual_stage_decrement_le_high_dimension B (d := d) hDim E hStage x hx
  have hBudget := actual_mixed_normalized_age_budget B 1 H.groupCore H.actualCore H.group_finite
    H.actual_finite groupAge_nonneg actualAge_nonneg H.finite_age
  have hAge := age_transfer coreRate_pos groupAge_nonneg actualAge_nonneg age_sum_pos
    (tendsto_actual_incoming_mean B 1) hBudget
    (Eventually.of_forall (core_mean_le_decrease H.groupCore H.decrease H.group_decrease))
    (Eventually.of_forall (core_mean_le_decrease H.actualCore H.decrease H.actual_decrease)) hPhysical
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
