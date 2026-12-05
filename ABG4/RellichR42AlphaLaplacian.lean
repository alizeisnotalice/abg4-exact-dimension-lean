module

public import ABG4.RellichR42ValueForcing

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Filter Harmonic InnerProductSpace MeasureTheory Metric Set
open ContinuousLinearMap
open scoped ContDiff Laplacian Topology

noncomputable section

private def plateIsometry : Ambient 2 →ₗᵢ[ℝ] Space where
  toLinearMap := r42Plate.toLinearMap
  norm_map' x := by
    exact le_antisymm (by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      change x 0^2 + x 1^2 + (0:ℝ)^2 ≤ x 0^2 + x 1^2
      simp
      ) (by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      change x 0^2 + x 1^2 ≤ x 0^2 + x 1^2 + (0:ℝ)^2
      simp)

private theorem r42Horizontal_basis (i : Fin 2) :
    r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem r42Horizontal_basis_vertical :
    r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  ext j
  fin_cases j <;> norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem laplacian_horizontal_lift {f : Ambient 2 → ℝ} {y : Space}
    (hf : ContDiffAt ℝ 2 f (r42Horizontal y)) :
    (Δ (f ∘ r42Horizontal)) y = (Δ f) (r42Horizontal y) := by
  obtain ⟨U, hU, hy, hfun⟩ :=
    (show ContDiffWithinAt ℝ 2 f univ (r42Horizontal y) from hf).contDiffOn' le_rfl (by simp)
  have hfU : ContDiffOn ℝ 2 f U := by simpa using hfun
  have hP : IsOpen (r42Horizontal ⁻¹' U) := hU.preimage r42Horizontal.continuous
  have h := r42Horizontal.iteratedFDerivWithin_comp_right hfU hU.uniqueDiffOn
    hP.uniqueDiffOn hy (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen (n := 2) hP hy,
    iteratedFDerivWithin_of_isOpen (n := 2) hU hy] at h
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have h01 (i : Fin 2) :
      (fun j : Fin 2 ↦ r42Horizontal
        (![EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc,
          EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc] j)) =
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] := by
    funext j
    fin_cases j <;> exact r42Horizontal_basis i
  have h2 : (fun j : Fin 2 ↦ r42Horizontal
      (![EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 2] j)) =
      0 := by
    funext j
    fin_cases j <;> exact r42Horizontal_basis_vertical
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc by rfl, h01, h01, h2]
  simp

/-- The bulk Laplacian of the physical old coefficient in the R42
forcing expansion. -/
theorem r42Alpha_laplacian_bound_of_old {U : Space → ℝ} {y : Space}
    (hAt : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y)))
    (h3 : ‖iteratedFDeriv ℝ 3 U (r42Plate (r42Horizontal y))‖ ≤ (2:ℝ)^28) :
    |(Δ (r42Alpha U ∘ r42Horizontal)) y| ≤ (2:ℝ)^31 := by
  let x := r42Horizontal y
  let p := r42Plate x
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  have hAt' : ContDiffAt ℝ 2 (fderiv ℝ U) p := hAt.fderiv_right (by norm_num)
  have hA : ContDiffAt ℝ 2 (r42Alpha U) x :=
    (hAt'.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const
  rw [laplacian_horizontal_lift hA]
  have hCap :=
    abs_laplacian_plate_normal_derivative_le plateIsometry hn x hAt h3
  exact hCap.trans (by norm_num)

theorem r42Alpha_laplacian_bound {D : Set Space} {o y : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74/100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) (hy : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100) :
    |(Δ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal)) y| ≤ (2 : ℝ)^31 := by
  let U := r42OddOld D o t lam
  let x := r42Horizontal y
  let p := r42Plate x
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative hn ht hlam hRight hc h0 hz hs hl
  have h3 : ‖iteratedFDeriv ℝ 3 U p‖ ≤ (168 * 256 * 16^3 : ℝ) :=
    norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 hn hc h0 hz hs hl hNorm hy (by norm_num)
  have hS := (r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry).2
  have hp : p ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hy.trans_lt (by norm_num)
  have hAt : ContDiffAt ℝ 3 U p :=
    ((hS p hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  exact r42Alpha_laplacian_bound_of_old hAt (h3.trans (by norm_num))

#print axioms r42Alpha_laplacian_bound

end

end ABG4.Periodic
