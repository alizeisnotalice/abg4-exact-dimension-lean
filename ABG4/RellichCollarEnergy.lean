module

public import ABG4.RellichWeakEnergy

/-!
# Caccioppoli control on boundary collars

A bound for the value of the zero-boundary harmonic function on the
larger collar gives a gradient energy bound on the smaller collar.
-/

@[expose] public noncomputable section

namespace ABG4.Rellich

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal Gradient Laplacian Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The energy in a smaller collar is bounded by the squared value bound
on the larger collar, times its volume and the squared cutoff slope.
The two collars may meet the boundary of the harmonicity domain. -/
theorem caccioppoli_energy_on_collar {D S T : Set E} (hD : IsOpen D)
    {u η : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hSm : MeasurableSet S) (hS : S ⊆ D) (hT : MeasurableSet T) (hTfin : volume T ≠ (⊤ : ℝ≥0∞))
    (hηS : ∀ x ∈ S, η x = 1) (hηT : ∀ x ∉ T, ∇ η x = 0)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (huT : ∀ x ∈ T, |u x| ≤ A)
    (hηgrad : ∀ x ∈ T, ‖∇ η x‖ ≤ C) :
    IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) S ∧
      (∫ x in S, ‖∇ u x‖ ^ 2) ≤ 4 * (volume.real T * (A^2 * C^2)) := by
  let e := fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2
  let b := fun x ↦ u x ^ 2 * ‖∇ η x‖ ^ 2
  have hE := caccioppoli_up_to_boundary hD hu huc huPos huD hη hηc hη₀
  have hEq (x : E) (hx : x ∈ S) : e x = ‖∇ u x‖ ^ 2 := by simp [e, hηS x hx]
  have hEi : IntegrableOn e S := hE.1.mono_set hS
  have hI : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) S :=
    hEi.congr_fun hEq hSm
  have hBmeas : Measurable b := by
    have hG : Continuous (∇ η) := by
      change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x))
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hη.continuous_fderiv one_ne_zero)
    exact (huc.measurable.pow_const 2).mul (hG.measurable.norm.pow_const 2)
  have hBzero (x : E) (hx : x ∉ T) : b x = 0 := by simp [b, hηT x hx]
  have hBbd (x : E) (hx : x ∈ T) : b x ≤ A^2 * C^2 := by
    have h₁ := (sq_le_sq₀ (abs_nonneg (u x)) hA).mpr (huT x hx)
    rw [sq_abs] at h₁
    have h₂ := (sq_le_sq₀ (norm_nonneg _) hC).mpr (hηgrad x hx)
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
  have hconst : IntegrableOn (fun _ : E ↦ A^2 * C^2) T := integrableOn_const hTfin
  have hBi : IntegrableOn b T :=
    hconst.mono_nonneg hBmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ by dsimp [b]; positivity)
      ((ae_restrict_mem hT).mono hBbd)
  have hB : (∫ x, b x) ≤ volume.real T * (A^2 * C^2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hBzero]
    calc
      _ ≤ ∫ x in T, A^2 * C^2 := setIntegral_mono_on hBi hconst hT hBbd
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  refine ⟨hI, ?_⟩
  calc
    _ = ∫ x in S, e x := setIntegral_congr_fun hSm fun x hx ↦ (hEq x hx).symm
    _ ≤ ∫ x in D, e x := setIntegral_mono_set hE.1
      (ae_of_all _ fun x ↦ by dsimp [e]; positivity) (Eventually.of_forall hS)
    _ ≤ 4 * ∫ x, b x := hE.2
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by norm_num)

/-- The collar estimate applies to the genuine Brownian outward potential,
including collars centered on a boundary edge or vertex. -/
theorem planarFluxPotential_energy_on_collar {n : ℕ}
    {D S T : Set (Harmonic.Ambient (n + 1))} {H : ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : Harmonic.upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ Harmonic.planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Harmonic.Ambient (n + 1),
        dist z x ≤ s ∧ Metric.ball z (a * s) ⊆ Dᶜ)
    {η : Harmonic.Ambient (n + 1) → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hSm : MeasurableSet S) (hS : S ⊆ D) (hT : MeasurableSet T) (hTfin : volume T ≠ (⊤ : ℝ≥0∞))
    (hηS : ∀ x ∈ S, η x = 1) (hηT : ∀ x ∉ T, ∇ η x = 0)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (huT : ∀ x ∈ T, |Harmonic.planarFluxPotential D x| ≤ A)
    (hηgrad : ∀ x ∈ T, ‖∇ η x‖ ≤ C) :
    let u := Harmonic.planarFluxPotential D
    IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) S ∧
      (∫ x in S, ‖∇ u x‖ ^ 2) ≤ 4 * (volume.real T * (A^2 * C^2)) := by
  exact caccioppoli_energy_on_collar hD
    (Harmonic.harmonicOnNhd_planarFluxPotential hD hUpper hLower)
    (Harmonic.continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior)
    (fun _ hx ↦ Harmonic.planarFluxPotential_pos hD hConnected hUpper hLower hx)
    (fun _ hx ↦ Harmonic.planarFluxPotential_eq_zero_of_notMem hD hx)
    hη hηc hη₀ hSm hS hT hTfin hηS hηT hA hC huT hηgrad

/-- Multiplication by a bounded collar weight, such as the gradient of
the Rellich seam cutoff, costs one factor of its upper bound. -/
theorem integral_collar_weight_mul_energy_le {S : Set E} (hS : MeasurableSet S)
    {u k : E → ℝ} (hk : AEStronglyMeasurable k (volume.restrict S))
    {K B : ℝ} (hK : 0 ≤ K) (hk₀ : ∀ x ∈ S, 0 ≤ k x)
    (hkB : ∀ x ∈ S, k x ≤ K)
    (hInt : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) S)
    (hE : (∫ x in S, ‖∇ u x‖ ^ 2) ≤ B) :
    IntegrableOn (fun x ↦ k x * ‖∇ u x‖ ^ 2) S ∧
      (∫ x in S, k x * ‖∇ u x‖ ^ 2) ≤ K * B := by
  have hAE := ae_restrict_mem (μ := volume) hS
  have hComp : ∀ᵐ x ∂volume.restrict S, k x * ‖∇ u x‖^2 ≤ K * ‖∇ u x‖^2 :=
    hAE.mono fun x hx ↦ mul_le_mul_of_nonneg_right (hkB x hx) (sq_nonneg _)
  have hPos : ∀ᵐ x ∂volume.restrict S, 0 ≤ k x * ‖∇ u x‖^2 :=
    hAE.mono fun x hx ↦ mul_nonneg (hk₀ x hx) (sq_nonneg _)
  have hMeas := hk.mul hInt.aestronglyMeasurable
  have hi := (hInt.const_mul K).mono_nonneg hMeas hPos hComp
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x in S, K * ‖∇ u x‖ ^ 2 := integral_mono_ae hi (hInt.const_mul K) hComp
    _ = K * ∫ x in S, ‖∇ u x‖ ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hK

/-- Dividing the Dirichlet energy by the collar radius costs the third
power of the radius in the corresponding squared-value estimate. -/
theorem caccioppoli_collar_leakage_le {D S T : Set E} (hD : IsOpen D)
    {u η : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, 0 ≤ η x)
    (hSm : MeasurableSet S) (hS : S ⊆ D) (hT : MeasurableSet T)
    (hηS : ∀ x ∈ S, η x = 1) (hηT : ∀ x ∉ T, ∇ η x = 0)
    (huT : IntegrableOn (fun x ↦ u x^2) T)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hηgrad : ∀ x ∈ T, ‖∇ η x‖ ≤ C / δ) :
    IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) S ∧
      (∫ x in S, ‖∇ u x‖ ^ 2) / δ ≤ 4 * C^2 * ((∫ x in T, u x^2) / δ^3) := by
  let e := fun x ↦ η x ^ 2 * ‖∇ u x‖ ^ 2
  let b := fun x ↦ u x ^ 2 * ‖∇ η x‖ ^ 2
  have hE := caccioppoli_up_to_boundary hD hu huc huPos huD hη hηc hη₀
  have hEq (x : E) (hx : x ∈ S) : e x = ‖∇ u x‖ ^ 2 := by simp [e,hηS x hx]
  have hInt := (hE.1.mono_set hS).congr_fun hEq hSm
  have hBmeas : Measurable b := by
    have hG : Continuous (∇ η) := by
      change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x))
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
    exact (huc.measurable.pow_const 2).mul (hG.measurable.norm.pow_const 2)
  have hzero (x : E) (hx : x ∉ T) : b x = 0 := by simp [b,hηT x hx]
  have hbd (x : E) (hx : x ∈ T) : b x ≤ (C / δ)^2 * (u x)^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (div_nonneg hC hδ.le)).mpr (hηgrad x hx)
    simpa only [b,mul_comm] using mul_le_mul_of_nonneg_right h (sq_nonneg (u x))
  have huC := huT.const_mul ((C / δ)^2)
  have hBint : IntegrableOn b T :=
    huC.mono_nonneg hBmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ by dsimp [b]; positivity)
      ((ae_restrict_mem hT).mono hbd)
  have hB : (∫ x, b x) ≤ (C / δ)^2 * ∫ x in T, (u x)^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
    exact setIntegral_mono_on hBint huC hT hbd
  have hGrad : (∫ x in S, ‖∇ u x‖ ^ 2) ≤ 4 * ((C / δ)^2 * ∫ x in T, (u x)^2) := by
    calc
      _ = ∫ x in S, e x := setIntegral_congr_fun hSm fun x hx ↦ (hEq x hx).symm
      _ ≤ ∫ x in D, e x := setIntegral_mono_set hE.1
        (ae_of_all _ fun x ↦ by dsimp [e]; positivity) (Eventually.of_forall hS)
      _ ≤ 4 * ∫ x, b x := hE.2
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by norm_num)
  refine ⟨hInt, (div_le_div_of_nonneg_right hGrad hδ.le).trans_eq ?_⟩
  rw [div_pow]
  ring

/-- If the larger collar has squared-value integral little-o of the third
power of its radius, the smaller collar's Dirichlet energy is little-o of
its radius. This requires no pointwise gradient estimate at the seams. -/
theorem tendsto_collar_gradient_leakage_of_value {D : Set E} (hD : IsOpen D)
    {u : E → ℝ} (hu : HarmonicOnNhd u D) (huc : Continuous u)
    (huPos : ∀ x ∈ D, 0 < u x) (huD : ∀ x ∉ D, u x = 0)
    (S T : ℕ → Set E) (η : ℕ → E → ℝ) (δ : ℕ → ℝ)
    (hδ : ∀ j, 0 < δ j)
    (hη : ∀ j, ContDiff ℝ 1 (η j)) (hηc : ∀ j, HasCompactSupport (η j))
    (hη₀ : ∀ j x, 0 ≤ η j x)
    (hSm : ∀ j, MeasurableSet (S j)) (hS : ∀ j, S j ⊆ D)
    (hT : ∀ j, MeasurableSet (T j))
    (hηS : ∀ j x, x ∈ S j → η j x = 1)
    (hηT : ∀ j x, x ∉ T j → ∇ (η j) x = 0)
    (huT : ∀ j, IntegrableOn (fun x ↦ u x^2) (T j))
    {C : ℝ} (hC : 0 ≤ C)
    (hηgrad : ∀ j x, x ∈ T j → ‖∇ (η j) x‖ ≤ C / δ j)
    (hValue : Tendsto (fun j ↦ (∫ x in T j, u x^2) / (δ j)^3) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (∫ x in S j, ‖∇ u x‖ ^ 2) / δ j) atTop (𝓝 0) := by
  have hUp (j : ℕ) := (caccioppoli_collar_leakage_le hD hu huc huPos huD
    (hη j) (hηc j) (hη₀ j) (hSm j) (hS j) (hT j) (hηS j) (hηT j) (huT j)
    hC (hδ j) (hηgrad j)).2
  have hNonneg (j : ℕ) : 0 ≤ (∫ x in S j, ‖∇ u x‖ ^ 2) / δ j :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (hδ j).le
  exact squeeze_zero hNonneg hUp (by simpa only [mul_zero] using hValue.const_mul (4 * C^2))

#print axioms caccioppoli_energy_on_collar
#print axioms planarFluxPotential_energy_on_collar
#print axioms integral_collar_weight_mul_energy_le
#print axioms caccioppoli_collar_leakage_le
#print axioms tendsto_collar_gradient_leakage_of_value

end ABG4.Rellich
