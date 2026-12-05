module

public import ABG4.RellichR42Rim

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Harmonic InnerProductSpace Set
open ContinuousLinearMap
open scoped ContDiff Laplacian Topology

noncomputable section

private def axisProjection (i : Fin 3) : Space →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i

private theorem axisProjection_basis (i j : Fin 3) :
    axisProjection i (EuclideanSpace.basisFun (Fin 3) ℝ j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [axisProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · simp [axisProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.single, h]

private theorem fderiv_axisCutoff_apply (i j : Fin 3) (y : Space) :
    fderiv ℝ (axisCutoff ∘ (axisProjection i)) y (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      if i = j then deriv axisCutoff (y i) else 0 := by
  have hd := axisCutoff_contDiff.differentiable (by norm_num)
  rw [fderiv_comp y (hd _) (axisProjection i).differentiableAt, comp_apply,
    (axisProjection i).fderiv, axisProjection_basis]
  by_cases h : i = j <;> simp [h, fderiv_eq_smul_deriv, axisProjection]

private theorem laplacian_axisCutoff (i : Fin 3) (y : Space) :
    (Δ (axisCutoff ∘ (axisProjection i))) y = deriv (deriv axisCutoff) (y i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hd : deriv (deriv axisCutoff) (y i) =
      iteratedFDeriv ℝ 2 axisCutoff (y i) (fun _ ↦ 1) := by
    rw [← iteratedDeriv_one (f := axisCutoff), ← iteratedDeriv_succ, iteratedDeriv_eq_iteratedFDeriv]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, hd]
  change (∑ j : Fin 3, iteratedFDeriv ℝ 2 (axisCutoff ∘ (axisProjection i))
    y ![e j,e j]) = _
  rw [(axisProjection i).iteratedFDeriv_comp_right axisCutoff_contDiff y (i := 2) (by norm_num)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · congr 1
    funext k
    fin_cases k <;>
      change axisProjection i (EuclideanSpace.basisFun (Fin 3) ℝ i) = 1 <;>
        rw [axisProjection_basis, ite_eq_left rfl]
  · intro j _ hj
    apply ContinuousMultilinearMap.map_coord_zero (i := 0)
    simp only [Matrix.cons_val_zero, axisProjection_basis, ite_eq_right (Ne.symm hj), e]
  · simp

theorem r42Taper_laplacian_bound (y : Space) :
    |(Δ (cutoff ∘ r42Horizontal)) y| ≤ 30 / width^2 := by
  let f := axisCutoff ∘ (axisProjection 0)
  let g := axisCutoff ∘ (axisProjection 1)
  have hf : ContDiffAt ℝ 2 f y :=
    (axisCutoff_contDiff.comp (axisProjection 0).contDiff).contDiffAt
  have hg : ContDiffAt ℝ 2 g y :=
    (axisCutoff_contDiff.comp (axisProjection 1).contDiff).contDiffAt
  have hχ : cutoff ∘ r42Horizontal = fun u ↦ f u * g u := by
    funext u
    rfl
  have hz : (∑ i : Fin 3, fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ i) *
    fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0 := by
    simp only [f, g, fderiv_axisCutoff_apply, Fin.sum_univ_three]
    norm_num
  rw [hχ, laplacian_product hf hg, hz, mul_zero, add_zero]
  have hb (i : Fin 3) : axisCutoff (y i) ∈ Icc (0 : ℝ) 1 :=
    smoothstep_bounds ((|y i|-core)/width)
  have hf0 : |f y| ≤ 1 := by
    change |axisCutoff (y 0)| ≤ 1
    rw [abs_of_nonneg (hb 0).1]
    exact (hb 0).2
  have hg0 : |g y| ≤ 1 := by
    change |axisCutoff (y 1)| ≤ 1
    rw [abs_of_nonneg (hb 1).1]
    exact (hb 1).2
  have hfs : |(Δ f) y| ≤ 15 / width^2 := by
    dsimp only [f]
    rw [laplacian_axisCutoff]
    exact axisCutoff_second_bound _
  have hgs : |(Δ g) y| ≤ 15 / width^2 := by
    dsimp only [g]
    rw [laplacian_axisCutoff]
    exact axisCutoff_second_bound _
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 15/width^2 + 15/width^2 := add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) hg0).trans hfs)
      ((mul_le_of_le_one_left (abs_nonneg _) hf0).trans hgs)
    _ = _ := by ring

theorem r42Taper_laplacian_zero_off_rim {y : Space} (hy : (cartCoordinates y).1 ∉ r42TaperRim) :
    (Δ (cutoff ∘ r42Horizontal)) y = 0 := by
  obtain ⟨c, hc⟩ := r42Taper_locally_const_off_rim hy
  rw [(laplacian_congr_nhds hc).eq_of_nhds]
  simp

#print axioms r42Taper_laplacian_bound
#print axioms r42Taper_laplacian_zero_off_rim

end

end ABG4.Periodic
