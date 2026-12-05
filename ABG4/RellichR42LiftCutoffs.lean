module

public import ABG4.RellichR42LiftGeometry
public import ABG4.RellichR42BulkWeak
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Function Harmonic InnerProductSpace Metric Set
open ContinuousLinearMap
open scoped ContDiff Gradient Topology

noncomputable section

theorem r42Horizontal_norm_le (y : Space) : ‖r42Horizontal y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three]
  change (y 0)^2 + (y 1)^2 ≤ (y 0)^2 + (y 1)^2 + (y 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem r42Plate_norm_for_lift (x : Ambient 2) : ‖r42Plate x‖ = ‖x‖ := by
  have he : ‖r42Plate x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    change (x 0)^2 + (x 1)^2 + (0:ℝ)^2 = (x 0)^2 + (x 1)^2
    ring
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)

theorem r42Norm_gradient_eq_fderiv (G : Space → ℝ) (y : Space) :
    ‖∇ G y‖ = ‖fderiv ℝ G y‖ := by
  rw [← toDual_gradient, (toDual ℝ Space).norm_map]

/-- The radial (C^2) energy cutoff. Its support is strictly within the
open radius-.469 physical comparison window. -/
def r42EnergyCutoff (y : Space) : ℝ :=
  TaperedGenerator.smoothstep ((‖y‖^2 - (46/100:ℝ)^2) / ((468/1000:ℝ)^2 - (46/100:ℝ)^2))

theorem r42EnergyCutoff_contDiff : ContDiff ℝ 2 r42EnergyCutoff :=
  smoothstep_contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem r42EnergyCutoff_bounds (y : Space) : r42EnergyCutoff y ∈ Icc 0 1 := smoothstep_bounds _

theorem r42EnergyCutoff_eq_one {y : Space} (hy : ‖y‖ ≤ (46/100:ℝ)) :
    r42EnergyCutoff y = 1 := by
  apply smoothstep_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hy)) (by norm_num)

theorem r42EnergyCutoff_eq_zero {y : Space} (hy : (468/1000:ℝ) ≤ ‖y‖) :
    r42EnergyCutoff y = 0 := by
  apply smoothstep_of_one_le
  rw [le_div_iff₀ (by norm_num : 0 < (468/1000:ℝ)^2 - (46/100:ℝ)^2), one_mul, sub_le_sub_iff_right]
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hy

theorem r42EnergyCutoff_tsupport : tsupport r42EnergyCutoff ⊆ closedBall 0 (468/1000) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h ↦ hy (r42EnergyCutoff_eq_zero h.le))

theorem r42EnergyCutoff_compact : HasCompactSupport r42EnergyCutoff :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) r42EnergyCutoff_tsupport

theorem r42EnergyCutoff_gradient_bound (y : Space) : ‖∇ r42EnergyCutoff y‖ ≤ 256 := by
  by_cases hy : y ∈ tsupport r42EnergyCutoff
  · have hyR : ‖y‖ ≤ (468/1000:ℝ) := by
      simpa only [mem_closedBall, dist_zero_right] using r42EnergyCutoff_tsupport hy
    let s : ℝ := (468/1000:ℝ)^2 - (46/100:ℝ)^2
    have hs : 0 < s := by norm_num [s]
    let A := fun w : Space ↦ (‖w‖^2 - (46/100:ℝ)^2) / s
    have hd : HasFDerivAt A (s⁻¹ • (2 • innerSL ℝ y)) y := by
      simpa only [A, div_eq_inv_mul] using
        ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const ((46/100:ℝ)^2)).const_mul s⁻¹
    have hf := ((smoothstep_contDiff.differentiable (by norm_num) (A y)).hasDerivAt.comp_hasFDerivAt y hd).fderiv
    change fderiv ℝ r42EnergyCutoff y = _ at hf
    rw [r42Norm_gradient_eq_fderiv, hf]
    rw [norm_smul, norm_smul]
    have hn : ‖(2 : ℕ) • innerSL ℝ y‖ ≤ 2 * ‖y‖ := by
      rw [two_nsmul, two_mul]
      exact (norm_add_le _ _).trans_eq (by rw [innerSL_apply_norm])
    have hnR : ‖(2 : ℝ) • innerSL ℝ y‖ ≤ 2 * ‖y‖ := by
      rw [norm_smul, innerSL_apply_norm]
      norm_num
    simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    calc
      _ ≤ (15/8) * (s⁻¹ * (2 * (468/1000:ℝ))) := by
        have hs' : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
        apply mul_le_mul (smoothstep_deriv_bound _) _ (mul_nonneg hs' (norm_nonneg _)) (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hs'
        trans 2 * ‖y‖
        · exact hn
        · exact mul_le_mul_of_nonneg_left hyR (by norm_num)
      _ ≤ _ := by norm_num [s]
  · rw [ABG4.Rellich.gradient_zero_off_tsupport_bulk hy, norm_zero]
    norm_num

/-- Signed vertical distance to the smooth tapered graph. -/
def r42VerticalDistance {T : Phase → ℝ} (d : PeriodicGraphData T) (y : Space) : ℝ :=
  y 2 - taperRoot d (r42Horizontal y)

/-- The boundary lift keeps its full trace through four mesh widths and
vanishes above eight. It is constant on the entire lower side. -/
def r42LiftCutoff {T : Phase → ℝ} (d : PeriodicGraphData T) (y : Space) : ℝ :=
  smoothstep ((r42VerticalDistance d y - 4*r42MeshWidth) / (4*r42MeshWidth))

theorem r42LiftCutoff_bounds {T : Phase → ℝ} (d : PeriodicGraphData T) (y : Space) :
    r42LiftCutoff d y ∈ Icc 0 1 := smoothstep_bounds _

theorem r42LiftCutoff_contDiff {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T) :
    ContDiff ℝ 2 (r42LiftCutoff d) := by
  let z := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hD : ContDiff ℝ 2 (r42VerticalDistance d) :=
    z.contDiff.sub ((taperRoot_contDiff d hT).comp r42Horizontal.contDiff)
  exact smoothstep_contDiff.comp ((hD.sub contDiff_const).div_const _)

theorem r42LiftCutoff_eq_one {T : Phase → ℝ} (d : PeriodicGraphData T) {y : Space}
    (hy : r42VerticalDistance d y ≤ 4*r42MeshWidth) :
    r42LiftCutoff d y = 1 := by
  apply smoothstep_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (mul_nonneg (by norm_num) r42MeshWidth_pos.le)

theorem r42LiftCutoff_eq_zero {T : Phase → ℝ} (d : PeriodicGraphData T) {y : Space}
    (hy : 8*r42MeshWidth ≤ r42VerticalDistance d y) :
    r42LiftCutoff d y = 0 := by
  apply smoothstep_of_one_le
  rw [le_div_iff₀ (mul_pos (by norm_num) r42MeshWidth_pos), one_mul]
  linarith

theorem r42LiftCutoff_gradient_bound {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ 1) (y : Space) :
    ‖∇ (r42LiftCutoff d) y‖ ≤ 1/r42MeshWidth := by
  let z := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  let f := taperRoot d
  let H := r42Horizontal
  let L := fderiv ℝ f (H y) ∘L H
  let δ := r42VerticalDistance d
  let K := fun x ↦ (δ x - 4*r42MeshWidth) / (4*r42MeshWidth)
  have hf : HasFDerivAt f (fderiv ℝ f (H y)) (H y) :=
    (((taperRoot_contDiff d hT).differentiable (by norm_num)) _).hasFDerivAt
  have hδ : HasFDerivAt δ (z - L) y := z.hasFDerivAt.sub (hf.comp y H.hasFDerivAt)
  have hK : HasFDerivAt K ((4*r42MeshWidth)⁻¹ • (z - L)) y := by
    simpa only [K, div_eq_inv_mul] using (hδ.sub_const (4*r42MeshWidth)).const_mul (4*r42MeshWidth)⁻¹
  have h := ((smoothstep_contDiff.differentiable (by norm_num) (K y)).hasDerivAt.comp_hasFDerivAt y hK).fderiv
  change fderiv ℝ (r42LiftCutoff d) y = _ at h
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖(fderiv ℝ f (H y)) (H v)‖ ≤ _
    exact ((fderiv ℝ f (H y)).le_opNorm (H v)).trans
      (mul_le_mul (hRootSlope _) (r42Horizontal_norm_le v) (norm_nonneg _) (by norm_num))
  have hz : ‖z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simpa only [one_mul, z, PiLp.proj_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v (2 : Fin 3)
  have hD := (norm_sub_le z L).trans (add_le_add hz hL)
  rw [r42Norm_gradient_eq_fderiv, h]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 4) r42MeshWidth_pos)]
  calc
    _ ≤ (15/8) * ((4*r42MeshWidth)⁻¹ * 2) := by
      have hτ : 0 ≤ (4*r42MeshWidth)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg (by norm_num) r42MeshWidth_pos.le)
      exact mul_le_mul (smoothstep_deriv_bound _) (mul_le_mul_of_nonneg_left
        (hD.trans_eq (by norm_num : (1:ℝ)+1 = 2)) hτ) (mul_nonneg hτ (norm_nonneg _)) (by norm_num)
    _ ≤ _ := by
      have hp := r42MeshWidth_pos.ne'
      rw [show (15/8:ℝ) * ((4*r42MeshWidth)⁻¹ * 2) = (15/16) * (1/r42MeshWidth) by
        field_simp [hp]; ring]
      exact mul_le_of_le_one_left (one_div_nonneg.mpr r42MeshWidth_pos.le) (by norm_num)

#print axioms r42EnergyCutoff_gradient_bound
#print axioms r42LiftCutoff_gradient_bound

end

end ABG4.Periodic
