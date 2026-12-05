module

public import ABG4.RellichWeakEnergy
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_zero_off_tsupport_bulk {φ : E → ℝ} {y : E}
    (hy : y ∉ tsupport φ) : ∇ φ y = 0 := by
  have h : fderiv ℝ φ y = 0 :=
    notMem_support.mp (fun hy' ↦ hy (tsupport_fderiv_subset ℝ (subset_tsupport _ hy')))
  apply (toDual ℝ E).injective
  rw [toDual_gradient, h, map_zero]

theorem weak_identity_restrict {Q : Set E} (hQ : IsOpen Q)
    {v φ : E → ℝ} (hv : ContDiffOn ℝ 2 v Q)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ Q) :
    (∫ x in Q, ⟪∇ v x, ∇ φ x⟫_ℝ) = -(∫ x in Q, (Δ v) x * φ x) := by
  have hφzero (x : E) (hx : x ∉ Q) : φ x = 0 :=
    notMem_support.mp (fun h ↦ hx (hφQ (subset_tsupport _ h)))
  have hφgzero (x : E) (hx : x ∉ Q) : ∇ φ x = 0 :=
    gradient_zero_off_tsupport_bulk (fun h ↦ hx (hφQ h))
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (Eventually.of_forall fun x hx ↦ by rw [hφgzero x hx, inner_zero_right]),
    setIntegral_eq_integral_of_ae_compl_eq_zero
      (Eventually.of_forall fun x hx ↦ by rw [hφzero x hx, mul_zero])]
  exact integral_inner_gradient_eq_neg_laplacian hQ hv hφ hφc hφQ

/-- The classical identity extends to an (L^2) closure of compactly
supported gradient pairs. Both test and gradient converge in the same
physical restriction measure. -/
theorem weak_identity_on_interior_gradient_pair_closure
    {Q : Set E} (hQ : IsOpen Q) {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Q)
    (hGrad : MemLp (∇ v) 2 (volume.restrict Q))
    (hLap : MemLp (Δ v) 2 (volume.restrict Q))
    {u : E → ℝ} {g : E → E} (hu : MemLp u 2 (volume.restrict Q))
    (hg : MemLp g 2 (volume.restrict Q))
    (hClosure : (hu.toLp u, hg.toLp g) ∈ closure
      {q : Lp ℝ 2 (volume.restrict Q) × Lp E 2 (volume.restrict Q) |
        ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Q ∧
          q.1 =ᵐ[volume.restrict Q] φ ∧ q.2 =ᵐ[volume.restrict Q] ∇ φ}) :
    (∫ x in Q, ⟪∇ v x, g x⟫_ℝ) = -(∫ x in Q, (Δ v) x * u x) := by
  let μ : Measure E := volume.restrict Q
  let A : Lp E 2 μ := hGrad.toLp (∇ v)
  let B : Lp ℝ 2 μ := hLap.toLp (Δ v)
  let S : Set (Lp ℝ 2 μ × Lp E 2 μ) :=
    {q | ⟪A, q.2⟫_ℝ = -⟪B, q.1⟫_ℝ}
  have hS : IsClosed S := by
    exact isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  have hA : A =ᵐ[μ] ∇ v := hGrad.coeFn_toLp
  have hB : B =ᵐ[μ] Δ v := hLap.coeFn_toLp
  have hSub : {q : Lp ℝ 2 μ × Lp E 2 μ |
        ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Q ∧
          q.1 =ᵐ[μ] φ ∧ q.2 =ᵐ[μ] ∇ φ} ⊆ S := by
    rintro q ⟨φ,hφ,hφc,hφQ,hq₁,hq₂⟩
    change ⟪A, q.2⟫_ℝ = -⟪B, q.1⟫_ℝ
    rw [L2.inner_def, L2.inner_def]
    have h₁ : (∫ x, ⟪A x, q.2 x⟫_ℝ ∂μ) = ∫ x in Q, ⟪∇ v x, ∇ φ x⟫_ℝ :=
      by
        apply integral_congr_ae
        filter_upwards [hA, hq₂] with x hx hy
        rw [hx, hy]
    have h₂ : (∫ x, ⟪B x, q.1 x⟫_ℝ ∂μ) = ∫ x in Q, (Δ v) x * φ x := by
      apply integral_congr_ae
      filter_upwards [hB, hq₁] with x h₁ h₂
      simp [h₁, h₂, mul_comm]
    rw [h₁,h₂]
    exact weak_identity_restrict hQ hv hφ hφc hφQ
  have h := closure_minimal hSub hS hClosure
  change ⟪A, hg.toLp g⟫_ℝ = -⟪B, hu.toLp u⟫_ℝ at h
  rw [L2.inner_def, L2.inner_def] at h
  have h₁ : (∫ x, ⟪A x, (hg.toLp g) x⟫_ℝ ∂μ) = ∫ x in Q, ⟪∇ v x, g x⟫_ℝ :=
    by
      apply integral_congr_ae
      filter_upwards [hA, hg.coeFn_toLp] with x hx hy
      rw [hx, hy]
  have h₂ : (∫ x, ⟪B x, (hu.toLp u) x⟫_ℝ ∂μ) = ∫ x in Q, (Δ v) x * u x := by
    apply integral_congr_ae
    filter_upwards [hB, hu.coeFn_toLp] with x h₁ h₂
    simp [h₁, h₂, mul_comm]
  rwa [h₁,h₂] at h

#print axioms weak_identity_on_interior_gradient_pair_closure

end

end ABG4.Rellich
