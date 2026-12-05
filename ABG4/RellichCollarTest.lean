module

public import ABG4.RellichCollarEnergy
public import ABG4.RellichClosedSeamCutoff

/-!
# Compact collar tests for the boundary Caccioppoli estimate
-/

@[expose] public noncomputable section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gradient_eq_fderiv (f : E → ℝ) (x : E) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

/-- A fixed compact spatial cutoff times one minus the seam cutoff
equals one on the smaller collar and has slope of order inverse radius. -/
theorem exists_caccioppoli_collar_test (S K : Set E) {ζ : E → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζb : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) (hζK : ∀ x ∈ K, ζ x = 1)
    {C : ℝ} (hC : 0 ≤ C) (hζgrad : ∀ x, ‖∇ ζ x‖ ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let T := tsupport ζ ∩ {x | infDist x S ≤ 16*δ}
    ∃ η : E → ℝ, ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
      (∀ x, 0 ≤ η x) ∧
      (∀ x ∈ K ∩ {x | infDist x S ≤ 4*δ}, η x = 1) ∧
      (∀ x ∉ T, ∇ η x = 0) ∧
      (∀ x, ‖∇ η x‖ ≤ (C+1) / δ) := by
  intro T
  let χ := closedSeamCutoff S (show 0 < 4*δ by positivity)
  let b := (fun _ : E ↦ (1 : ℝ)) - χ
  let η := ζ * b
  have hχ : ContDiff ℝ 1 χ := (contDiff_closedSeamCutoff S _).of_le (by simp)
  have hb : ContDiff ℝ 1 b := contDiff_const.sub hχ
  have hη : ContDiff ℝ 1 η := hζ.mul hb
  have hηc : HasCompactSupport η := hζc.mul_right
  have hbBd (x : E) : 0 ≤ b x ∧ b x ≤ 1 := by
    have hx := closedSeamCutoff_mem_Icc S (show 0 < 4*δ by positivity) x
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have hCut (x : E) (hx : x ∈ K ∩ {x | infDist x S ≤ 4*δ}) : η x = 1 := by
    have hχx := closedSeamCutoff_zero (show 0 < 4*δ by positivity) hx.2
    simp [η,b,χ,hχx,hζK x hx.1]
  have hZero (x : E) (hx : x ∉ T) : ∇ η x = 0 := by
    have hηeq : η =ᶠ[𝓝 x] fun _ ↦ 0 := by
      by_cases hs : x ∈ tsupport ζ
      · have hd : 16 * δ < infDist x S := lt_of_not_ge fun h ↦ hx ⟨hs,h⟩
        have hd' : 4 * (4 * δ) < infDist x S := by linarith
        filter_upwards [(tendsto_const_nhds.eventually_lt
          (lipschitz_infDist_pt S).continuous.continuousAt hd')] with y hy
        have hχy := closedSeamCutoff_one (show 0 < 4*δ by positivity) hy.le
        simp [η,b,χ,hχy]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
        simp [η,hy]
    rw [hηeq.gradient_eq, gradient_fun_const]
  have hGrad (x : E) : ‖∇ η x‖ ≤ (C+1) / δ := by
    have hBdχ : ‖fderiv ℝ χ x‖ ≤ 1/(4*δ) := by
      rw [← norm_gradient_eq_fderiv]
      exact norm_gradient_closedSeamCutoff_le S (show 0 < 4*δ by positivity) x
    have hDb : fderiv ℝ b x = -fderiv ℝ χ x := by
      unfold b
      rw [fderiv_sub (differentiableAt_const _) (hχ.differentiable one_ne_zero x)]
      simp
    have hBz : ‖fderiv ℝ ζ x‖ ≤ C := by
      rw [← norm_gradient_eq_fderiv]
      exact hζgrad x
    rw [norm_gradient_eq_fderiv, show η = ζ*b from rfl,
      fderiv_mul (hζ.differentiable one_ne_zero x) (hb.differentiable one_ne_zero x)]
    calc
      _ ≤ ‖ζ x • fderiv ℝ b x‖ + ‖b x • fderiv ℝ ζ x‖ := norm_add_le _ _
      _ ≤ 1/(4*δ) + C := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hDb, norm_neg,
          abs_of_nonneg (hζb x).1, abs_of_nonneg (hbBd x).1]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hζb x).2).trans hBdχ)
          ((mul_le_of_le_one_left (norm_nonneg _) (hbBd x).2).trans hBz)
      _ ≤ _ := by
        apply (le_div_iff₀ hδ).mpr
        have hEq : (1/(4*δ)+C)*δ = 1/4 + C*δ := by field_simp
        rw [hEq]
        nlinarith [mul_le_mul_of_nonneg_left hδ₁ hC]
  exact ⟨η,hη,hηc,fun x ↦ mul_nonneg (hζb x).1 (hbBd x).1,hCut,hZero,hGrad⟩

/-- On the actual Brownian domain, squared-value leakage on the larger
collar is sufficient for gradient leakage on the smaller collar. The
auxiliary test is constructed from the actual closed seam distance. -/
theorem tendsto_planarFluxPotential_collar_gradient_of_value {n : ℕ}
    {D K S : Set (Harmonic.Ambient (n+1))} {H : ℝ}
    (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : Harmonic.upperHalfSpace n ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ Harmonic.planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Harmonic.Ambient (n+1),
        dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ)
    (hK : MeasurableSet K) (hKD : K ⊆ D)
    {ζ : Harmonic.Ambient (n+1) → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζb : ∀ x, ζ x ∈ Icc (0 : ℝ) 1) (hζK : ∀ x ∈ K, ζ x = 1)
    {C : ℝ} (hC : 0 ≤ C) (hζgrad : ∀ x, ‖∇ ζ x‖ ≤ C)
    {δ : ℕ → ℝ} (hδpos : ∀ j, 0 < δ j) (hδbd : ∀ j, δ j ≤ 1)
    (hValue : let u := Harmonic.planarFluxPotential D
      Tendsto (fun j ↦ (∫ x in tsupport ζ ∩ {x | infDist x S ≤ 16*δ j}, u x^2) /
        (δ j)^3) atTop (𝓝 0)) :
    let u := Harmonic.planarFluxPotential D
    Tendsto (fun j ↦ (∫ x in K ∩ {x | infDist x S ≤ 4*δ j}, ‖∇ u x‖ ^ 2) /
      δ j) atTop (𝓝 0) := by
  intro u
  let A (j : ℕ) := K ∩ {x | infDist x S ≤ 4*δ j}
  let T (j : ℕ) := tsupport ζ ∩ {x | infDist x S ≤ 16*δ j}
  have htm (j : ℕ) : IsClosed {x : Harmonic.Ambient (n+1) | infDist x S ≤ 16*δ j} :=
    isClosed_le (lipschitz_infDist_pt S).continuous continuous_const
  have hTc (j : ℕ) : IsCompact (T j) := hζc.inter_right (htm j)
  have hAm (j : ℕ) : MeasurableSet (A j) := hK.inter
    (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const).measurableSet
  have hx (j : ℕ) :=
    exists_caccioppoli_collar_test S K hζ hζc hζb hζK hC hζgrad (hδpos j) (hδbd j)
  obtain ⟨η,hη,hηc,hη₀,hηA,hηT,hgrad⟩ : ∃ (η : ℕ → Harmonic.Ambient (n+1) → ℝ),
      (∀ j, ContDiff ℝ 1 (η j)) ∧ (∀ j, HasCompactSupport (η j)) ∧
      (∀ j x, 0 ≤ η j x) ∧ (∀ j, ∀ x ∈ A j, η j x = 1) ∧
      (∀ j, ∀ x ∉ T j, ∇ (η j) x = 0) ∧ (∀ j x, ‖∇ (η j) x‖ ≤ (C+1) / δ j) := by
    choose η hη hηc hη₀ hηA hηT hgrad using hx
    exact ⟨η,hη,hηc,hη₀,hηA,hηT,hgrad⟩
  have huc := Harmonic.continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower hExterior
  exact tendsto_collar_gradient_leakage_of_value hD
    (Harmonic.harmonicOnNhd_planarFluxPotential hD hUpper hLower) huc
    (fun _ hx ↦ Harmonic.planarFluxPotential_pos hD hConnected hUpper hLower hx)
    (fun _ hx ↦ Harmonic.planarFluxPotential_eq_zero_of_notMem hD hx)
    A T η δ hδpos hη hηc hη₀ hAm (fun _ _ hx ↦ hKD hx.1)
    (fun j ↦ (hTc j).measurableSet) hηA hηT
    (fun j ↦ (huc.pow 2).continuousOn.integrableOn_compact (hTc j))
    (by positivity) (fun j x _ ↦ hgrad j x) hValue

#print axioms exists_caccioppoli_collar_test
#print axioms tendsto_planarFluxPotential_collar_gradient_of_value

end ABG4.Rellich
