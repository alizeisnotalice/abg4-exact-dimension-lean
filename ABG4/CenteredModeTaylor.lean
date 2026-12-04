module

public import ABG4.ModalPartialJet

@[expose] public section

namespace ABG4.CenteredModeTaylor

open Set
open scoped ContDiff
open ABG4.ModalPartialJet ABG4.Periodic

/-- The two increments are the vertical decay argument and the phase angle
along a line segment through the center of a phase slab. -/
noncomputable def wave (k : ℕ) (a b c d t : ℝ) : ℝ :=
  Real.exp (a+b*t)*cycle k (c+d*t)

private theorem affine_deriv (b a t : ℝ) : HasDerivAt (fun s => a+b*s) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem wave_deriv (k : ℕ) (a b c d t : ℝ) :
    HasDerivAt (wave k a b c d)
      (b*wave k a b c d t+d*wave (k+1) a b c d t) t := by
  have f := (affine_deriv b a t).exp
  have g := (cycle_deriv k (c+d*t)).comp t (affine_deriv d c t)
  convert f.mul g using 1
  · rfl
  · simp only [wave, Function.comp_apply]
    ring

noncomputable def waveSecond (k : ℕ) (a b c d t : ℝ) : ℝ :=
  b^2*wave k a b c d t+2*b*d*wave (k+1) a b c d t+d^2*wave (k+2) a b c d t

theorem wave_deriv₂ (k : ℕ) (a b c d t : ℝ) :
    HasDerivAt (deriv (wave k a b c d)) (waveSecond k a b c d t) t := by
  have h : deriv (wave k a b c d) = fun s => b*wave k a b c d s+d*wave (k+1) a b c d s :=
    funext fun s => (wave_deriv k a b c d s).deriv
  rw [h]
  convert ((wave_deriv k a b c d t).const_mul b).add
    ((wave_deriv (k+1) a b c d t).const_mul d) using 1
  unfold waveSecond
  rw [show k+1+1 = k+2 by omega]
  ring

noncomputable def waveThird (k : ℕ) (a b c d t : ℝ) : ℝ :=
  b^3*wave k a b c d t+3*b^2*d*wave (k+1) a b c d t+
    3*b*d^2*wave (k+2) a b c d t+d^3*wave (k+3) a b c d t

theorem wave_deriv₃ (k : ℕ) (a b c d t : ℝ) :
    HasDerivAt (deriv (deriv (wave k a b c d))) (waveThird k a b c d t) t := by
  rw [show deriv (deriv (wave k a b c d)) = waveSecond k a b c d from
    funext fun s => (wave_deriv₂ k a b c d s).deriv]
  unfold waveSecond
  convert (((wave_deriv k a b c d t).const_mul (b^2)).add
    ((wave_deriv (k+1) a b c d t).const_mul (2*b*d))).add
    ((wave_deriv (k+2) a b c d t).const_mul (d^2)) using 1
  unfold waveThird
  rw [show k+1+1 = k+2 by omega, show k+2+1 = k+3 by omega]
  ring

private theorem wave_abs {a b c d t E : ℝ} (k : ℕ)
    (hE : Real.exp (a+b*t) ≤ E) : |wave k a b c d t| ≤ E := by
  unfold wave
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (cycle_abs _ _)).trans hE

theorem waveThird_bound {a b c d t E : ℝ} (k : ℕ) (hE : Real.exp (a+b*t) ≤ E) :
    |waveThird k a b c d t| ≤ (|b|+|d|)^3*E := by
  unfold waveThird
  let F := wave k a b c d t
  let G := wave (k+1) a b c d t
  let H := wave (k+2) a b c d t
  let K := wave (k+3) a b c d t
  calc
    |b^3*F+3*b^2*d*G+3*b*d^2*H+d^3*K| ≤
      |b^3*F|+|3*b^2*d*G|+|3*b*d^2*H|+|d^3*K| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ = |b|^3* |F|+3* |b|^2* |d| * |G|+3* |b| * |d|^2* |H|+|d|^3* |K| := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    _ ≤ |b|^3*E+3* |b|^2* |d| *E+3* |b| * |d|^2*E+|d|^3*E := by
      have hF : |F| ≤ E := wave_abs k hE
      have hG : |G| ≤ E := wave_abs (k+1) hE
      have hH : |H| ≤ E := wave_abs (k+2) hE
      have hK : |K| ≤ E := wave_abs (k+3) hE
      gcongr
    _ = _ := by ring

noncomputable def waveTaylor (k : ℕ) (a b c d : ℝ) : ℝ :=
  wave k a b c d 0 +
    (b*wave k a b c d 0+d*wave (k+1) a b c d 0)+waveSecond k a b c d 0/2

/-- Centered second-order Taylor evaluation with a third-order remainder.
The majorant is the shell exponential times the cube of the sum of the
absolute phase and decay increments, divided by six. -/
theorem wave_taylor_bound (k : ℕ) (a b c d E : ℝ)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, Real.exp (a+b*t) ≤ E) :
    |wave k a b c d 1-waveTaylor k a b c d| ≤ (|b|+|d|)^3*E/6 := by
  let F := wave k a b c d
  have hF {n : ℕ∞ω} : ContDiff ℝ n F := by
    have hc := cycle_smooth k (n := n)
    unfold F wave
    fun_prop
  let s := uIcc (0:ℝ) 1
  have h0 : (0:ℝ) ∈ s := left_mem_uIcc
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc (by norm_num : (0:ℝ) ≠ 1)
  obtain ⟨y,hy,hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) (f := F) (by norm_num : (0:ℝ) ≠ 1) (hF.contDiffOn)
  have hy' : y ∈ Icc (0:ℝ) 1 := by
    simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using Ioo_subset_Icc_self hy
  have hd₁ : iteratedDerivWithin 1 F s 0 = deriv F 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hF.contDiffAt h0, iteratedDeriv_one]
  have hd₂ : iteratedDerivWithin 2 F s 0 = waveSecond k a b c d 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hF.contDiffAt h0,
      iteratedDeriv_succ, iteratedDeriv_one, (wave_deriv₂ k a b c d 0).deriv]
  have hd₃ : iteratedDeriv 3 F y = waveThird k a b c d y := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, (wave_deriv₃ k a b c d y).deriv]
  have hTaylor : taylorWithinEval F 2 s 0 1 = waveTaylor k a b c d := by
    rw [show 2 = 1+1 from rfl, taylorWithinEval_succ,
      show 1 = 0+1 from rfl, taylorWithinEval_succ, hd₁, hd₂,
      (wave_deriv k a b c d 0).deriv]
    norm_num [waveTaylor, F, div_eq_mul_inv, mul_comm]
  change F 1 - taylorWithinEval F 2 s 0 1 = _ at hEq
  rw [hTaylor, hd₃] at hEq
  norm_num at hEq
  rw [hEq, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  exact div_le_div_of_nonneg_right (waveThird_bound k (hE y hy')) (by norm_num)

/-- The prefactors for any mixed Fourier partial and any number of horizontal
masks multiply the same centered Taylor remainder. -/
theorem modal_taylor_bound (i : Index) (m : ℕ) (k : ℤ × ℤ) (q : Phase) (z du dv dz E : ℝ)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ E) :
    let b := rate m*dz
    let d := (k.1:ℝ)*du+(k.2:ℝ)*dv
    let P := waveTaylor (i.u+i.v) (rate m*z) b ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2) d
    |mode i m k (q.1+du,q.2+dv) (z+dz)-coefficient i m k*P| ≤
      |coefficient i m k| *((|b|+|d|)^3*E/6) := by
  dsimp only
  have he : rate m * (z+dz) = rate m*z+(rate m*dz)*1 := by ring
  have hp : (k.1:ℝ)*(q.1+du)+(k.2:ℝ)*(q.2+dv) =
      (k.1:ℝ)*q.1+(k.2:ℝ)*q.2+((k.1:ℝ)*du+(k.2:ℝ)*dv)*1 := by ring
  simp only [mode, he, hp, ← mul_sub, abs_mul]
  simpa only [wave, abs_mul] using
    mul_le_mul_of_nonneg_left (wave_taylor_bound (i.u+i.v) _ _ _ _ E hE)
      (abs_nonneg (coefficient i m k))

open Finset

/-- The cell evaluator first sums each raw coefficient at the center. This
polynomial uses those sums before inserting the horizontal and vertical
increment intervals, preserving the cancellations between modes. -/
noncomputable def centeredPoly (F : Index → ℝ) (i : Index) (du dv dz : ℝ) : ℝ :=
  F i+du*F i.upU+dv*F i.upV+dz*F i.upZ+
    du^2*F i.upU.upU/2+dv^2*F i.upV.upV/2+dz^2*F i.upZ.upZ/2+
    du*dv*F i.upU.upV+du*dz*F i.upU.upZ+dv*dz*F i.upV.upZ

theorem centeredPoly_mode (i : Index) (m : ℕ) (k : ℤ × ℤ) (q : Phase) (z du dv dz : ℝ) :
    centeredPoly (fun j => mode j m k q z) i du dv dz =
      coefficient i m k*waveTaylor (i.u+i.v) (rate m*z) (rate m*dz)
        ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2) ((k.1:ℝ)*du+(k.2:ℝ)*dv) := by
  simp only [centeredPoly, mode, coefficient, waveTaylor, waveSecond, wave, Index.upU, Index.upV,
    Index.upZ, mul_zero, add_zero, pow_succ]
  rw [show i.u+1+i.v = i.u+i.v+1 by omega,
    show i.u+(i.v+1) = i.u+i.v+1 by omega,
    show i.u+1+1+i.v = i.u+i.v+2 by omega,
    show i.u+(i.v+1+1) = i.u+i.v+2 by omega,
    show i.u+1+(i.v+1) = i.u+i.v+2 by omega]
  ring

private theorem centeredPoly_linear (i : Index) (z du dv dz : ℝ) :
    centeredPoly (fun j => linearPart j z) i du dv dz = linearPart i (z+dz) := by
  simp only [centeredPoly, linearPart_upU, linearPart_upV, mul_zero, zero_div, add_zero]
  rw [show i.upU.upZ = i.upZ.upU from rfl, show i.upV.upZ = i.upZ.upV from rfl,
    linearPart_upU, linearPart_upV]
  unfold linearPart
  have h₂ : (i.upZ.upZ).u+(i.upZ.upZ).v = i.u+i.v := rfl
  have h₁ : i.upZ.u+i.upZ.v = i.u+i.v := rfl
  rw [h₂,h₁]
  split_ifs
  · cases hi : i.z with
    | zero => simp [Index.upZ, hi]; ring
    | succ n => cases n <;> simp [Index.upZ, hi]
  · simp

theorem centeredPoly_add (F G : Index → ℝ) (i : Index) (du dv dz : ℝ) :
    centeredPoly (fun a => F a+G a) i du dv dz =
      centeredPoly F i du dv dz + centeredPoly G i du dv dz := by
  unfold centeredPoly
  ring

theorem centeredPoly_const_mul (F : Index → ℝ) (b : ℝ) (i : Index) (du dv dz : ℝ) :
    centeredPoly (fun a => b*F a) i du dv dz = b*centeredPoly F i du dv dz := by
  unfold centeredPoly
  ring

theorem centeredPoly_sum {β : Type*} (s : Finset β) (F : β → Index → ℝ)
    (i : Index) (du dv dz : ℝ) :
    centeredPoly (fun a => ∑ k ∈ s, F k a) i du dv dz =
      ∑ k ∈ s, centeredPoly (F k) i du dv dz := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centeredPoly]
  | insert k s hk ih => simp only [sum_insert hk, centeredPoly_add, ih]

private theorem centeredPoly_raw (i : Index) (q : Phase) (z du dv dz : ℝ) :
    centeredPoly (fun j => raw j q z) i du dv dz =
      linearPart i (z+dz) + ∑ m ∈ shells, ∑ k ∈ modes m,
        weight m*centeredPoly (fun j => mode j m k q z) i du dv dz := by
  simp only [raw, centeredPoly_add, centeredPoly_linear, centeredPoly_sum, centeredPoly_const_mul]

noncomputable def rawTail (i : Index) (du dv dz : ℝ) (E : ℕ → ℝ) : ℝ :=
  ∑ m ∈ shells, ∑ k ∈ modes m,
    |weight m| * |coefficient i m k| *
      ((|rate m*dz|+|(k.1:ℝ)*du+(k.2:ℝ)*dv|)^3*E m/6)

/-- Centered raw-jet remainder for the exact finite sum. The exponential
majorants are shellwise, so they can be supplied once per cell and shell. -/
theorem raw_centered_bound (i : Index) (q : Phase) (z du dv dz : ℝ) (E : ℕ → ℝ)
    (hE : ∀ m ∈ shells, ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ E m) :
    |raw i (q.1+du,q.2+dv) (z+dz)-centeredPoly (fun j => raw j q z) i du dv dz| ≤
      rawTail i du dv dz E := by
  rw [centeredPoly_raw, raw, add_sub_add_left_eq_sub]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ m ∈ shells, |∑ k ∈ modes m, weight m *
        (mode i m k (q.1+du,q.2+dv) (z+dz)-centeredPoly (fun a => mode a m k q z) i du dv dz)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ rawTail i du dv dz E := by
      apply sum_le_sum
      intro m hm
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, centeredPoly_mode]
      have h := mul_le_mul_of_nonneg_left (modal_taylor_bound i m k q z du dv dz (E m) (hE m hm))
        (abs_nonneg (weight m))
      simpa only [mul_assoc] using h

end ABG4.CenteredModeTaylor
