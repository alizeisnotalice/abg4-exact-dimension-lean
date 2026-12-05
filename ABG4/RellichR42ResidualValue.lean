module

public import ABG4.RellichR42FullForcing

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Harmonic InnerProductSpace Metric Set
open ContinuousLinearMap
open scoped ContDiff Laplacian

noncomputable section

private theorem r42Normal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem r42Height_eq (y : Space) : plateHeight r42Normal y = y 2 := by
  rw [plateHeight_apply, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private theorem r42_reflect_height (y : Space) :
    plateHeight r42Normal (plateReflection r42Normal y) = -plateHeight r42Normal y := by
  rw [plateReflection_apply r42Normal_norm, map_sub, map_smul, smul_eq_mul,
    plateHeight_apply r42Normal r42Normal, real_inner_self_eq_norm_sq, r42Normal_norm]
  rw [← plateHeight_apply]
  ring

private theorem r42Plate_radius_of_outer {y : Space}
    (h₀ : |y 0| ≤ core + width) (h₁ : |y 1| ≤ core + width) :
    ‖r42Plate (r42Horizontal y)‖ ≤ (355/1000 : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 355/1000)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (y 0)^2 + (y 1)^2 + (0:ℝ)^2 ≤ _
  norm_num only [zero_pow, Nat.succ_ne_zero, not_false_eq_true, add_zero]
  have hC : 0 ≤ core + width := add_nonneg core_pos.le width_pos.le
  have hx := (sq_le_sq₀ (abs_nonneg _) hC).2 h₀
  have hy := (sq_le_sq₀ (abs_nonneg _) hC).2 h₁
  rw [sq_abs] at hx hy
  exact (add_le_add hx hy).trans (by norm_num [core, width, Certificate.a, Certificate.w])

private theorem r42TaperedAlpha_bound
    {D : Set Space} {o y : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) :
    |r42TaperedAlpha (r42OddOld D o t lam) (r42Horizontal y)| ≤ 128 := by
  by_cases hy : |y 0| ≤ core + width ∧ |y 1| ≤ core + width
  · have h := r42Alpha_bounds hD hUpper hLower hCont ht hlam hOldGeometry hRight
      (r42Plate_radius_of_outer hy.1 hy.2)
    have hχ := cutoff_bounds (r42Horizontal y)
    unfold r42TaperedAlpha
    rw [abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/16).trans h.1),
      abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_right ((by norm_num : (0 : ℝ) ≤ 1/16).trans h.1) hχ.2).trans h.2
  · have hχ : cutoff (r42Horizontal y) = 0 := by
      apply cutoff_eq_zero
      change core + width ≤ |y 0| ∨ core + width ≤ |y 1|
      exact Or.imp (fun h ↦ (lt_of_not_ge h).le) (fun h ↦ (lt_of_not_ge h).le) (not_and_or.mp hy)
    simp [r42TaperedAlpha, hχ]

/-- The actual normalized R42 residual has the uniform value bound used
in the interior and boundary Caccioppoli test. -/
theorem r42Residual_value_bound
    {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier D ∩ E,
      ‖p - o‖ ≤ (355 / 1000 : ℝ) * t ∧ plateHeight r42Normal (p - o) = 0)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hDepth : ∀ x ∈ E, ‖x - o‖ ≤ (39 / 100 : ℝ) * t →
      -(2 * epsilon * t) < plateHeight r42Normal (x - o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {y : Space} (hy : ‖y‖ ≤ 47/100) (hyE : o + t • y ∈ E) (hyDepth : -2 * epsilon ≤ y 2) :
    |r42Residual D E o t lam y| ≤ (2:ℝ)^15 * epsilon := by
  have hOldLower : ∀ x ∈ D, -H ≤ planarHeight x := fun x hx ↦ hLower x (hDE hx)
  have hεsmall : epsilon < 1/(2 : ℝ)^12 := by norm_num [epsilon, Certificate.eps]
  obtain ⟨hM₀, hM, hOld, hNew⟩ := traceBound_lt_two_pow_thirteen_eps_of_physical_site
    hD hE hDE hUpper hLower hContD hContE hGraft o r42Normal r42Normal_norm
    ht hlam epsilon_pos hεsmall hTraceGeometry hOldGeometry hDepth hRight
  let V := normalizedPotential E (t * lam) (o + t • y)
  let Uo := r42OddOld D o t lam
  let u := oldSiteProfile D o t (t * lam)
  have huD : Continuous u ∧ (∀ p, 0 ≤ u p) ∧ (∀ p, plateHeight r42Normal p = 0 → u p = 0) ∧
      ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {p | 0 < plateHeight r42Normal p}) ∧
      (∀ p ∈ ball 0 (74 / 100) ∩ {p | 0 < plateHeight r42Normal p}, (Δ u) p = 0) :=
    oldSiteProfile_flat_data hD hUpper hOldLower hContD ht (mul_pos ht hlam) hOldGeometry
  obtain ⟨huc, hu₀, huz, huc3, hΔu⟩ := huD
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative r42Normal_norm ht hlam hRight huc hu₀ huz huc3 hΔu
  have hyD : o + t • y ∈ D ↔ 0 < y 2 := by
    have hdist : ‖o + t • y - o‖ ≤ (74/100 : ℝ) * t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (hy.trans (by norm_num)) ht.le).trans_eq (mul_comm _ _)
    rw [hOldGeometry _ hdist, add_sub_cancel_left, map_smul, smul_eq_mul, r42Height_eq]
    exact mul_pos_iff_of_pos_left ht
  have hCorrection : |V - Uo y| ≤ (2^13 + 512) * epsilon := by
    by_cases hySign : 0 < y 2
    · obtain ⟨h₀, h₁⟩ := hOld _ (hyD.2 hySign)
      have heq : Uo y = normalizedPotential D (t * lam) (o + t • y) := by
        unfold Uo r42OddOld oddHalfBallData
        rw [ite_eq_left (by rw [r42Height_eq]; exact hySign.le),
          oldSiteProfile_eq_of_norm_le (hy.trans (by norm_num))]
      rw [heq, abs_of_nonneg h₀]
      exact h₁.trans (hM.le.trans (by linarith only [epsilon_pos.le]))
    · have hNew' := hNew _ ⟨hyE, mt hyD.1 hySign⟩
      have hOldSmall : |Uo y| ≤ 512 * epsilon := by
        by_cases hzero : y 2 = 0
        · have hz : plateHeight r42Normal y = 0 := (r42Height_eq y).trans hzero
          change |oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u y| ≤ _
          rw [oddHalfBallData, ite_eq_left hz.ge, huz y hz, abs_zero]
          exact mul_nonneg (by norm_num) epsilon_pos.le
        · have hz : plateHeight r42Normal y < 0 := by rw [r42Height_eq]; exact lt_of_le_of_ne (le_of_not_gt hySign) hzero
          let p := plateReflection r42Normal y
          have hp : 0 < plateHeight r42Normal p := by rw [r42_reflect_height]; exact neg_pos.mpr hz
          have hpNorm : ‖p‖ / (74/100 : ℝ) ≤ 47/74 := by
            rw [(plateReflection r42Normal).norm_map]
            exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 74/100)).2 (hy.trans_eq (by norm_num))
          have hpCap := (halfBallProfile_div_height_bounds (by norm_num) r42Normal_norm
            huc hu₀ huz huc3 hΔu hNorm hpNorm (by norm_num) hp).2
          have hUp : u p ≤ 256 * plateHeight r42Normal p := by
            apply (div_le_iff₀ hp).1
            exact hpCap.trans (by norm_num)
          change |oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u y| ≤ _
          rw [oddHalfBallData, ite_eq_right (not_le.mpr hz), abs_neg, abs_of_nonneg (hu₀ p)]
          refine hUp.trans ?_
          rw [r42_reflect_height, r42Height_eq]
          linarith only [hyDepth]
      calc
        _ ≤ |V| + |Uo y| := abs_sub _ _
        _ ≤ (2^13 + 512) * epsilon := by
          rw [abs_of_nonneg hNew'.1]
          linarith only [hNew'.2, hM, hOldSmall]
  have hA := r42TaperedAlpha_bound hD hUpper hOldLower hContD ht hlam hOldGeometry hRight (y := y)
  have hB : |r42B y| ≤ 6*epsilon := scaledG_sub_height_bound _ hyDepth
  have hAB : |r42TaperedAlpha Uo (r42Horizontal y) * r42B y| ≤ 128 * (6*epsilon) := by
    rw [abs_mul]
    exact mul_le_mul hA hB (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans (by linarith only [hCorrection, hAB, epsilon_pos.le])

#print axioms r42Residual_value_bound

end

end ABG4.Periodic
