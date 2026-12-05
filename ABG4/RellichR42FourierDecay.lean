module

public import ABG4.TaperedGenerator

@[expose] public section

namespace ABG4.Periodic

open Finset Harmonic
open scoped ContDiff

noncomputable section

private theorem spectral_scale_mass :
    ∑ m ∈ shells, |(numerator m : ℝ)| / 10000000 * Real.sqrt m ≤ 9 := by
  have root (m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hm : (m : ℝ) ≤ q ^ 2) :
      Real.sqrt m ≤ q := (Real.sqrt_le_left hq).2 hm
  have h1 := root 1 1 (by norm_num) (by norm_num)
  have h3 := root 3 (7/4) (by norm_num) (by norm_num)
  have h4 := root 4 2 (by norm_num) (by norm_num)
  have h7 := root 7 (8/3) (by norm_num) (by norm_num)
  have h12 := root 12 (7/2) (by norm_num) (by norm_num)
  have h13 := root 13 (29/8) (by norm_num) (by norm_num)
  have h19 := root 19 (35/8) (by norm_num) (by norm_num)
  have h21 := root 21 (37/8) (by norm_num) (by norm_num)
  norm_num [shells, numerator, Finset.sum_insert] at *
  linarith only [h1, h3, h4, h7, h12, h13, h19, h21]

private theorem spectral_mode_weights {m : ℕ} (hm : m ∈ shells) :
    ∑ _k ∈ modes m, |weight m| = |(numerator m : ℝ)| / 10000000 := by
  have hcard : 0 < (modes m).card := by
    simp only [shells, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hcard' : (0 : ℝ) < (modes m).card := by exact_mod_cast hcard
  simp only [sum_const, nsmul_eq_mul, weight, abs_div, abs_of_pos hcard',
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000000)]
  field_simp [hcard'.ne']

private def normalCoordinate : Space →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2

private def horizontalWave (k : ℤ × ℤ) : Space →L[ℝ] ℝ :=
  waveX k • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
    waveY k • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1

private theorem mode_hasFDerivAt (k : ℤ × ℤ) (m : ℕ) (x : Space) :
    HasFDerivAt (physicalMode k m)
      (Real.cos (horizontalWave k x) •
          (Real.exp (-Real.sqrt m * x 2) • ((-Real.sqrt m) • normalCoordinate)) +
        Real.exp (-Real.sqrt m * x 2) •
          ((-Real.sin (horizontalWave k x)) • horizontalWave k)) x := by
  have he := (((-Real.sqrt (m:ℝ)) • normalCoordinate).hasFDerivAt (x := x)).exp
  have hc := ((horizontalWave k).hasFDerivAt (x := x)).cos
  convert he.mul hc using 1
  · funext y
    rfl
  · change _ = _ + _
    rw [add_comm]
    rfl

private theorem mode_horizontal_derivative_bound {m : ℕ} (hm : 1 ≤ m)
    {k : ℤ × ℤ} (hk : shellIndex k = m) (x : Space) (hz : 0 ≤ x 2) (i : Fin 2) :
    |fderiv ℝ (physicalMode k m) x (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤
      Real.sqrt m * Real.exp (-x 2) := by
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs : waveX k ^ 2 + waveY k ^ 2 = (m : ℝ) := by
    have h := wave_norm_sq k
    rw [h]
    exact_mod_cast hk
  have hWave :
      |horizontalWave k (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ Real.sqrt m := by
    rw [Real.le_sqrt (abs_nonneg _) hm', sq_abs]
    fin_cases i <;>
      norm_num [horizontalWave, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · nlinarith only [hs, sq_nonneg (waveY k)]
    · nlinarith only [hs, sq_nonneg (waveX k)]
  have hNormal : normalCoordinate (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) = 0 := by
    fin_cases i <;> norm_num [normalCoordinate, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have h1 : 1 ≤ Real.sqrt (m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hExp : Real.exp (-Real.sqrt m * x 2) ≤ Real.exp (-x 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right h1 hz])
  rw [(mode_hasFDerivAt k m x).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hNormal, mul_zero, zero_add, abs_mul, abs_neg, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-Real.sqrt m * x 2) *
        |horizontalWave k (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    _ ≤ _ := by
      rw [mul_comm (Real.sqrt _)]
      gcongr

/-- The physical horizontal derivatives of the actual R42 Fourier field decay
exponentially with a certified constant 9. -/
theorem physicalG_horizontal_derivative_bound (x : Space) (hz : 0 ≤ x 2) (i : Fin 2) :
    |fderiv ℝ physicalG x (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤
      9 * Real.exp (-x 2) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc
  have hMode (m : ℕ) (k : ℤ × ℤ) :
      DifferentiableAt ℝ (fun x => weight m * physicalMode k m x) x :=
    ((mode_hasFDerivAt k m x).const_mul (weight m)).differentiableAt
  have hShell (m : ℕ) :
      DifferentiableAt ℝ (fun x => ∑ k ∈ modes m, weight m * physicalMode k m x) x :=
    DifferentiableAt.fun_sum fun k _ => hMode m k
  have hLinear : DifferentiableAt ℝ (fun x : Space => x 2 - (523/500:ℝ)) x :=
    normalCoordinate.differentiableAt.sub_const _
  have hz0 : normalCoordinate e = 0 := by
    fin_cases i <;> norm_num [e, normalCoordinate, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  unfold physicalG
  rw [fderiv_fun_add hLinear (DifferentiableAt.fun_sum fun m _ => hShell m)]
  change |(fderiv ℝ (fun x : Space => normalCoordinate x - (523/500:ℝ)) x) e + _| ≤ _
  have hBase := (normalCoordinate.hasFDerivAt (x := x)).sub_const (523/500 : ℝ)
  rw [hBase.fderiv, hz0, zero_add]
  rw [fderiv_fun_sum (fun m _ => hShell m)]
  have eval_sum {J : Type} (s : Finset J) (f : J → Space →L[ℝ] ℝ) :
      (∑ j ∈ s, f j) e = ∑ j ∈ s, f j e := map_sum (ContinuousLinearMap.apply ℝ ℝ e) f s
  change |(∑ m ∈ shells, fderiv ℝ (fun y => ∑ k ∈ modes m,
    weight m * physicalMode k m y) x) e| ≤ _
  rw [eval_sum shells (fun m => fderiv ℝ (fun y => ∑ k ∈ modes m,
    weight m * physicalMode k m y) x)]
  calc
    _ ≤ ∑ m ∈ shells,
        ∑ k ∈ modes m, |weight m| * (Real.sqrt m * Real.exp (-x 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [fderiv_fun_sum (fun k _ => hMode m k)]
      change |(∑ k ∈ modes m, fderiv ℝ (fun y => weight m * physicalMode k m y) x) e| ≤ _
      rw [eval_sum (modes m) (fun k => fderiv ℝ (fun y => weight m * physicalMode k m y) x)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [((mode_hasFDerivAt k m x).const_mul (weight m)).fderiv,
        smul_apply, smul_eq_mul, abs_mul]
      have hn : 1 ≤ m := by
        simp only [shells, mem_insert, mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hm21 : m ≤ 21 := by
        simp only [shells, mem_insert, mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hb := mode_horizontal_derivative_bound hn ((mem_modes hm21 k).mp hk).2 x hz i
      rw [(mode_hasFDerivAt k m x).fderiv] at hb
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = (∑ m ∈ shells, |(numerator m : ℝ)| / 10000000 * Real.sqrt m) * Real.exp (-x 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_mul, spectral_mode_weights hm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right spectral_scale_mass (Real.exp_nonneg _)

#print axioms physicalG_horizontal_derivative_bound

end

end ABG4.Periodic
