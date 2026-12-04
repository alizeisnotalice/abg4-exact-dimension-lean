module

public import ABG4.Endpoint
public import ABG4.Information
public import ABG4.Innovations

@[expose] public section
namespace ABG4
open MeasureTheory ProbabilityTheory Filter Finset Harmonic
open scoped ENNReal Topology

/-- Predictable rates concern averages of true conditional expectations.
The marginal second moment controls the residual martingale. -/
structure PredictableRate {X : Type*} [m : MeasurableSpace X]
    (μ : Measure X) (ℱ : Filtration ℕ m) (Y : ℕ → X → ℝ) (p low high : ℝ) : Prop where
  adapted : ∀ n, StronglyMeasurable[ℱ (n+1)] (Y n)
  second : ∀ n, MemLp (Y n) 2 μ
  moment : ∃ V : ℝ, 0 ≤ V ∧ ∀ n, ∫ z, (Y n z)^2 ∂μ ≤ V
  conditional : ∀ᵐ z ∂μ, Tendsto (fun n : ℕ =>
    (∑ k ∈ range n, (μ[Y k | ℱ k]) z)/n -
      mix ((prefixCount p n : ℝ)/n) low high) atTop (𝓝 0)

theorem PredictableRate.realized {X : Type*} [m : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m} {Y : ℕ → X → ℝ}
    {p low high : ℝ} (H : PredictableRate μ ℱ Y p low high) :
    ∀ᵐ z ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, Y k z)/n -
      mix ((prefixCount p n : ℝ)/n) low high) atTop (𝓝 0) := by
  obtain ⟨V, hV, hv⟩ := H.moment
  filter_upwards [conditional_block_strong_law ℱ Y H.adapted H.second hV hv,
    H.conditional] with z h₁ h₂
  convert h₁.add h₂ using 1
  · funext n
    simp only [sum_sub_distrib, sub_div]
    ring
  · simp

noncomputable def informationIncrement {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : ℕ → X → Set X) (k : ℕ) (z : X) : ℝ :=
  -Real.log (conditionalWeight μ (K k z) (K (k+1) z))

def clockIncrement {X : Type*} (C : ℕ → X → ℝ) (k : ℕ) (z : X) : ℝ :=
  C (k+1) z - C k z

/-- The conditional expectations of the true cylinder information and
clock increments yield the pathwise rate premises of the endpoint lemma. -/
theorem ae_cylinder_estimates_of_predictable_rates
    (μ : Measure (Ambient 3)) [IsProbabilityMeasure μ] {p h₀ h₁ χ₀ χ₁ : ℝ}
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ambient 3)))
    (K : ℕ → Ambient 3 → Set (Ambient 3)) (C I O : ℕ → Ambient 3 → ℝ)
    (HI : PredictableRate μ ℱ (informationIncrement μ K) p h₀ h₁)
    (HC : PredictableRate μ ℱ (clockIncrement C) p χ₀ χ₁)
    (geometry : ∀ᵐ z ∂μ,
      (∀ n, 0 < μ.real (K n z)) ∧
      (∀ᶠ n in atTop, Metric.ball z (Real.exp (-(I n z))) ≤ᵐ[μ] K n z) ∧
      (∀ᶠ n in atTop, K n z ≤ᵐ[μ] Metric.ball z (Real.exp (-(O n z)))) ∧
      Tendsto (fun n : ℕ => I n z/n-C n z/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => O n z/n-C n z/n) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, CylinderEstimates μ z p h₀ h₁ χ₀ χ₁ := by
  filter_upwards [geometry, HI.realized, HC.realized] with z hz hi hc
  obtain ⟨hm, hin, hout, hI, hO⟩ := hz
  refine ⟨fun n => K n z, fun n => C n z, fun n => I n z, fun n => O n z,
    hm, hin, hout, ?_, ?_, hI, hO⟩
  · have root : Tendsto (fun n : ℕ => Real.log (μ.real (K 0 z))/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    convert hi.sub root using 1
    · funext n
      have sumI := conditional_information_sum μ (fun j => K j z) hm n
      change (∑ k ∈ range n, informationIncrement μ K k z) = _ at sumI
      change -Real.log (μ.real (K n z)) / n - mix _ _ _ = _
      rw [sumI]
      ring
    · simp
  · have root : Tendsto (fun n : ℕ => C 0 z/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    convert hc.add root using 1
    · funext n
      have sumC : (∑ k ∈ range n, clockIncrement C k z) = C n z-C 0 z := by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih, clockIncrement]; ring
      rw [sumC]
      ring
    · simp

/-- Predictable rates and Euclidean trapping for the actual whole Brownian
law imply the calibrated exponent. -/
theorem brownian_endpoint_of_predictable_rates
    (D : Set (Ambient 3)) (pole : Ambient 3) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hpole : pole ∈ D)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ambient 3)))
    (K : ℕ → Ambient 3 → Set (Ambient 3)) (C I O : ℕ → Ambient 3 → ℝ)
    (HI : PredictableRate (harmonicMeasure D pole) ℱ (informationIncrement (harmonicMeasure D pole) K)
      (density endpoint (2*χ₀) χ₀ h₁ χ₁) (2*χ₀) h₁)
    (HC : PredictableRate (harmonicMeasure D pole) ℱ (clockIncrement C)
      (density endpoint (2*χ₀) χ₀ h₁ χ₁) χ₀ χ₁)
    (geometry : ∀ᵐ z ∂harmonicMeasure D pole,
      (∀ n, 0 < (harmonicMeasure D pole).real (K n z)) ∧
      (∀ᶠ n in atTop, Metric.ball z (Real.exp (-(I n z))) ≤ᵐ[harmonicMeasure D pole] K n z) ∧
      (∀ᶠ n in atTop, K n z ≤ᵐ[harmonicMeasure D pole] Metric.ball z (Real.exp (-(O n z)))) ∧
      Tendsto (fun n : ℕ => I n z/n-C n z/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => O n z/n-C n z/n) atTop (𝓝 0)) :
    harmonicMeasure D pole (frontier D)ᶜ = 0 ∧
    (∀ᵐ z ∂harmonicMeasure D pole,
      Tendsto (localDimensionQuotient (harmonicMeasure D pole) z) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension (harmonicMeasure D pole) = ENNReal.ofReal endpoint := by
  let μ := harmonicMeasure D pole
  have : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure (by decide) pole hD hb
  exact brownian_endpoint_of_cylinder_estimates D pole hD hb hpole c₀ c₁ surplus
    (ae_cylinder_estimates_of_predictable_rates μ ℱ K C I O HI HC geometry)

end ABG4
