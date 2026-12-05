module

public import ABG4.RellichR42SiteTrace
public import ABG4.PhysicalEntropyNear

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear
open Filter Harmonic MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- Euclidean vector of the three Cartesian directional derivatives. -/
def cartDerivativeVector (A : (Phase × ℝ) →L[ℝ] ℝ) : Space :=
  WithLp.toLp 2 (fun i ↦ A (cartAxis i))

theorem cartDerivativeVector_sub (A B : (Phase × ℝ) →L[ℝ] ℝ) :
    cartDerivativeVector (A-B) = cartDerivativeVector A - cartDerivativeVector B := by
  ext i
  rfl

theorem norm_cartDerivativeVector_within (K : Set (Phase × ℝ)) (f : Phase × ℝ → ℝ)
    (w : Phase × ℝ) :
    ‖cartDerivativeVector (fderivWithin ℝ f K w)‖ = Real.sqrt (cartGradSqWithin K f w) := by
  have h : ‖cartDerivativeVector (fderivWithin ℝ f K w)‖^2 = cartGradSqWithin K f w := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The one-sided gradient error yields the scalar flux error at every
regular bottom point. The second term is the ordinary pointwise error in
approximating the smooth comparator gradient by the model gradient. -/
theorem r42_flux_error_of_one_sided_gradients
    {K : Set (Phase × ℝ)} {w : Phase × ℝ} {u g : Phase × ℝ → ℝ} {b : Space} {C : ℝ}
    (hK : UniqueDiffWithinAt ℝ K w) (hu : DifferentiableWithinAt ℝ u K w)
    (hg : DifferentiableAt ℝ g w)
    (hModel : ‖cartDerivativeVector (fderiv ℝ g w) - b‖ ≤ C) :
    |‖cartDerivativeVector (fderivWithin ℝ u K w)‖ - ‖b‖| ≤
      Real.sqrt (cartGradSqWithin K (u-g) w) + C := by
  let A := cartDerivativeVector (fderivWithin ℝ u K w)
  let B := cartDerivativeVector (fderiv ℝ g w)
  have hEq : ‖A-B‖ = Real.sqrt (cartGradSqWithin K (u-g) w) := by
    rw [← norm_cartDerivativeVector_within, fderivWithin_sub hK hu hg.differentiableWithinAt,
      fderivWithin_eq_fderiv hK hg, cartDerivativeVector_sub]
  calc
    _ ≤ ‖A-b‖ := abs_norm_sub_norm_le _ _
    _ = ‖(A-B)+(B-b)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖A-B‖+‖B-b‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hEq.le hModel

private theorem r42_trace_sqrt_integrable {X : Type*} [MeasurableSpace X]
    {σ : Measure X} [IsFiniteMeasure σ] {e : X → ℝ} (hInt : Integrable e σ)
    (hPos : ∀ᵐ x ∂σ, 0 ≤ e x) :
    Integrable (fun x ↦ Real.sqrt (e x)) σ ∧ Integrable (fun x ↦ (Real.sqrt (e x))^2) σ := by
  refine ⟨?_, hInt.congr (hPos.mono fun x hx ↦ (Real.sq_sqrt hx).symm)⟩
  refine (hInt.abs.add (integrable_const (μ := σ) 1)).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hInt.aestronglyMeasurable) ?_
  filter_upwards [hPos] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ |e x| + 1
  rw [abs_of_nonneg hx]
  nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt (e x) - 1)]

/-- The Rellich square-moment bound with the certified pointwise model
defect produces the exact (Q) projected (L^2) budget. -/
theorem r42_flux_L2_of_rellich_budget {X : Type*} [MeasurableSpace X]
    {σ : Measure X} [IsFiniteMeasure σ] {q model e : X → ℝ}
    (hq : AEStronglyMeasurable q σ) (hm : AEStronglyMeasurable model σ)
    (he : Integrable e σ) (he₀ : ∀ᵐ x ∂σ, 0 ≤ e x) (hArea : σ.real univ ≤ 1)
    (hEnergy : (∫ x, e x ∂σ) ≤ (Certificate.sqrtRellich : ℝ)^2)
    (hLink : ∀ᵐ x ∂σ, |q x-model x| ≤ Real.sqrt (e x) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2)) :
    Integrable (fun x ↦ q x-model x) σ ∧ Integrable (fun x ↦ (q x-model x)^2) σ ∧
      (∫ x, (q x-model x)^2 ∂σ) ≤ (Certificate.Q : ℝ)^2 := by
  let C := (2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2
  let S := (Certificate.sqrtRellich : ℝ)
  let g := fun x ↦ Real.sqrt (e x)
  have hC : 0 ≤ C := by norm_num [C, Certificate.eps, Certificate.delta]
  have hS : 0 < S := by norm_num [S, Certificate.sqrtRellich]
  obtain ⟨hg,hg₂⟩ := r42_trace_sqrt_integrable he he₀
  change Integrable g σ at hg
  change Integrable (fun x ↦ (g x)^2) σ at hg₂
  have hSq : (∫ x, (g x)^2 ∂σ) ≤ S^2 := by
    refine (integral_congr_ae ?_).trans_le hEnergy
    filter_upwards [he₀] with x hx
    exact Real.sq_sqrt hx
  have hL1 := trace_L1_le hg hg₂ hS (a := 1) zero_lt_one hSq (by simpa using hArea)
  have hL1' : (∫ x, g x ∂σ) ≤ S := by
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _), g, mul_one] using hL1
  have hE : Integrable (fun x ↦ q x-model x) σ :=
    (hg.add (integrable_const C)).mono' (hq.sub hm)
      (hLink.mono fun x hx ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hx)
  have hgPlus : Integrable (fun x ↦ (g x+C)^2) σ := by
    have h := (hg₂.add (hg.const_mul (2*C))).add (integrable_const (C^2))
    convert h using 1
    funext x
    simp only [Pi.add_apply]
    ring
  have hSqAE : ∀ᵐ x ∂σ, (q x-model x)^2 ≤ (g x+C)^2 := by
    filter_upwards [hLink] with x hx
    rw [← sq_abs (q x-model x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hE₂ : Integrable (fun x ↦ (q x-model x)^2) σ := by
    apply hgPlus.mono' ((hq.sub hm).pow 2)
    filter_upwards [hSqAE] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hInt := integral_mono_ae hE₂ hgPlus hSqAE
  have hEq :
      (∫ x, (g x+C)^2 ∂σ) =
        (∫ x, (g x)^2 ∂σ) + (2*C)*(∫ x, g x ∂σ) + σ.real univ*C^2 := by
    have h1 : Integrable (fun x ↦ (g x)^2 + (2*C)*g x) σ :=
      hg₂.add (hg.const_mul (2*C))
    have h2 : Integrable (fun _ : X ↦ C^2) σ := integrable_const _
    calc
      _ = ∫ x, ((g x)^2 + (2*C)*g x) + C^2 ∂σ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ x, (g x)^2 + (2*C)*g x ∂σ) + (∫ _ : X, C^2 ∂σ) :=
        integral_add h1 h2
      _ = _ := by
        rw [integral_add hg₂ (hg.const_mul (2*C)), integral_const_mul, integral_const, smul_eq_mul]
  have hQ : S+C = (Certificate.Q : ℝ) := by
    unfold Certificate.Q
    push_cast
    dsimp only [S, C]
    norm_num
    ring
  refine ⟨hE,hE₂,hInt.trans ?_⟩
  rw [hEq, ← hQ]
  have hA := mul_le_mul_of_nonneg_right hArea (sq_nonneg C)
  have hB := mul_le_mul_of_nonneg_left hL1' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  nlinarith only [hSq,hA,hB]

/-- From the actual Rellich residual trace and the local model-gradient
comparison, obtain the R42 normalized core mass and entropy estimates before
period averaging. The remaining inputs identify the physical projected
densities and bound the two actual graph Jacobians. -/
theorem r42_core_entropy_of_rellich_budget {X : Type*} [MeasurableSpace X]
    {σ : Measure X} [IsFiniteMeasure σ] {q model e Jactual Jmodel : X → ℝ}
    (hq : AEStronglyMeasurable q σ) (hm : AEStronglyMeasurable model σ)
    (hJaMeas : AEStronglyMeasurable Jactual σ) (hJmMeas : AEStronglyMeasurable Jmodel σ)
    (hq₀ : 0 ≤ᵐ[σ] q) (hModel : ∀ᵐ x ∂σ, 1/128 ≤ model x ∧ model x ≤ 2048)
    (hJa : ∀ᵐ x ∂σ, 0 ≤ Jactual x ∧ Jactual x ≤ 2)
    (hJ : ∀ᵐ x ∂σ, |Jactual x - Jmodel x| ≤ (Certificate.J : ℝ))
    (he : Integrable e σ) (he₀ : ∀ᵐ x ∂σ, 0 ≤ e x) (hArea : σ.real univ ≤ 1)
    (hEnergy : (∫ x, e x ∂σ) ≤ (Certificate.sqrtRellich : ℝ)^2)
    (hLink : ∀ᵐ x ∂σ, |q x-model x| ≤ Real.sqrt (e x) +
      ((2 : ℝ)^33 * (Certificate.eps : ℝ) + (2 : ℝ)^29 * (Certificate.delta : ℝ)^2)) :
    |∫ x, Jactual x*q x - Jmodel x*model x ∂σ| ≤
      2*(Certificate.Q : ℝ)+2048*(Certificate.J : ℝ) ∧
    |∫ x, Jactual x*fluxEntropy (q x) - Jmodel x*fluxEntropy (model x) ∂σ| ≤
      2*(10*(Certificate.Q : ℝ)+128*(Certificate.Q : ℝ)^2)+2^15*(Certificate.J : ℝ) := by
  obtain ⟨h₁,h₂,hTrace⟩ := r42_flux_L2_of_rellich_budget hq hm he he₀ hArea hEnergy hLink
  exact core_trace_bounds hq hm hJaMeas hJmMeas h₁ h₂ hq₀ hModel hJa
    (by exact_mod_cast (show 0 < Certificate.Q by decide +kernel))
    (by exact_mod_cast (show 0 ≤ Certificate.J by decide +kernel)) hJ hArea hTrace

private theorem abs_graph_jacobian_sub_le (a b : ℝ) :
    |Real.sqrt (1+a^2) - Real.sqrt (1+b^2)| ≤ |a-b| := by
  let u := (WithLp.toLp 2 ((1 : ℝ),a) : WithLp 2 (ℝ × ℝ))
  let v := (WithLp.toLp 2 ((1 : ℝ),b) : WithLp 2 (ℝ × ℝ))
  have h := abs_norm_sub_norm_le u v
  rw [WithLp.prod_norm_eq_of_L2 u, WithLp.prod_norm_eq_of_L2 v,
    WithLp.prod_norm_eq_of_L2 (u-v)] at h
  simpa [u, v, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using h

/-- The published Jacobian perturbation budget for the actual rounded graph
compared to the actual smooth tapered graph, in projected coordinates. -/
theorem ae_r42_graphJacobian_error {T : Phase → ℝ}
    (d : ABG4.TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (ABG4.TaperedGenerator.taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ ABG4.TaperedGenerator.fieldVertical x
      (ABG4.TaperedGenerator.taperRoot d x))
    (hRise : ABG4.Rellich.RoundedRiseBudget
      (ABG4.RoundedGenerator.roundedNodeHeight (ABG4.TaperedGenerator.taperRoot d)))
    (A : Set Phase) :
    ∀ᵐ p ∂volume.restrict A,
      let J := rellichGraphJacobian ((ABG4.TaperedGenerator.profile d).height ∘ rellichHorizontalPoint)
      let J₀ := rellichGraphJacobian (ABG4.TaperedGenerator.taperRoot d ∘ rellichHorizontalPoint)
      (0 ≤ J p ∧ J p ≤ 2) ∧ |J p - J₀ p| ≤ (Certificate.J : ℝ) := by
  let P := (ABG4.TaperedGenerator.profile d).height
  let r := ABG4.TaperedGenerator.taperRoot d
  filter_upwards [ABG4.Rellich.ae_r42_taperedProfile_fderiv_error d hT hL hV A] with p hp
  let x := rellichHorizontalPoint p
  have hr := (ABG4.TaperedGenerator.taperRoot_contDiff d hT).differentiable (by norm_num) x
  have hSlope : ‖fderiv ℝ P x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
      (ABG4.Rellich.taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hJs := rellichSlopeSq_comp_horizontalPoint p hp.1
  have hJs₀ := rellichSlopeSq_comp_horizontalPoint p hr
  dsimp only
  rw [rellichGraphJacobian, rellichGraphJacobian, hJs, hJs₀]
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr
    have hS := pow_le_pow_left₀ (norm_nonneg _) hSlope 2
    change 1 + ‖fderiv ℝ P x‖ ^ 2 ≤ _
    nlinarith only [hS]
  · change |Real.sqrt (1+‖fderiv ℝ P x‖^2)-Real.sqrt (1+‖fderiv ℝ r x‖^2)| ≤ _
    refine ((abs_graph_jacobian_sub_le _ _).trans (abs_norm_sub_norm_le _ _)).trans (hp.2.trans ?_)
    norm_num [Certificate.J, Certificate.delta]

#print axioms ae_r42_graphJacobian_error

#print axioms r42_flux_error_of_one_sided_gradients
#print axioms r42_core_entropy_of_rellich_budget

end
end ABG4.Periodic
