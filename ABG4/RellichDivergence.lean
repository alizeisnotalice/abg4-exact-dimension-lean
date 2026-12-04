module

public import ABG4.PeriodicGenerator
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace ABG4.Periodic

open scoped ContDiff Laplacian
open ContinuousLinearMap

/-- The Cartesian axes of the two horizontal coordinates and the vertical coordinate. -/
def cartAxis (i : Fin 3) : Phase × ℝ :=
  ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)] i

noncomputable def cartPartial (v : Phase × ℝ → ℝ) (i : Fin 3) (w : Phase × ℝ) : ℝ :=
  fderiv ℝ v w (cartAxis i)

noncomputable def cartGradSq (v : Phase × ℝ → ℝ) (w : Phase × ℝ) : ℝ :=
  ∑ i : Fin 3, cartPartial v i w ^ 2

noncomputable def cartLaplacian (v : Phase × ℝ → ℝ) (w : Phase × ℝ) : ℝ :=
  ∑ i : Fin 3, cartPartial (cartPartial v i) i w

noncomputable def rellichComponent (v η : Phase × ℝ → ℝ) (i : Fin 3) (w : Phase × ℝ) : ℝ :=
  η w * ((if i = 2 then cartGradSq v w else 0) -
    2 * cartPartial v 2 w * cartPartial v i w)

theorem cartPartial_contDiff {v : Phase × ℝ → ℝ} {n : ℕ∞ω}
    (hv : ContDiff ℝ (n + 1) v) (i : Fin 3) : ContDiff ℝ n (cartPartial v i) :=
  (hv.fderiv_right le_rfl).clm_apply contDiff_const

theorem cartGradSq_contDiff {v : Phase × ℝ → ℝ} {n : ℕ∞ω}
    (hv : ContDiff ℝ (n + 1) v) : ContDiff ℝ n (cartGradSq v) :=
  ContDiff.sum fun i _ => (cartPartial_contDiff hv i).pow 2

theorem rellichComponent_contDiff {v η : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hη : ContDiff ℝ 1 η) (i : Fin 3) :
    ContDiff ℝ 1 (rellichComponent v η i) := by
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  have hsq : ContDiff ℝ 1 (fun w => if i = 2 then cartGradSq v w else 0) := by
    split_ifs
    · exact cartGradSq_contDiff hv'
    · exact contDiff_const
  exact hη.mul (hsq.sub ((contDiff_const.mul (cartPartial_contDiff hv' 2)).mul
    (cartPartial_contDiff hv' i)))

private theorem cartPartial_cartPartial {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin 3) (w : Phase × ℝ) : cartPartial (cartPartial v i) j w =
      fderiv ℝ (fderiv ℝ v) w (cartAxis j) (cartAxis i) := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num : (1 : ℕ∞ω) ≠ 0) w
  change fderiv ℝ (fun x => fderiv ℝ v x (cartAxis i)) w (cartAxis j) = _
  rw [fderiv_clm_apply hd (differentiableAt_const (cartAxis i))]
  simp

theorem cartPartial_comm {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin 3) (w : Phase × ℝ) :
    cartPartial (cartPartial v i) j w = cartPartial (cartPartial v j) i w := by
  have hsymm := hv.contDiffAt (x := w)
    |>.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [cartPartial_cartPartial hv, cartPartial_cartPartial hv]
  exact hsymm.eq (cartAxis j) (cartAxis i)

private theorem cartPartial_cartGradSq {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (j : Fin 3) (w : Phase × ℝ) :
    cartPartial (cartGradSq v) j w =
      ∑ i : Fin 3, 2 * cartPartial v i w * cartPartial (cartPartial v i) j w := by
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  have hd (i : Fin 3) := (cartPartial_contDiff hv' i).differentiable (by norm_num) w
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun x => cartPartial v i x ^ 2) w := fun i _ => (hd i).pow 2
  unfold cartGradSq
  change fderiv ℝ (fun x => ∑ i : Fin 3, cartPartial v i x ^ 2) w (cartAxis j) = _
  rw [fderiv_fun_sum hs]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_pow 2 (hd i)]
  simp [cartPartial]

private theorem cartPartial_rellichComponent {v η : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hη : ContDiff ℝ 1 η) (i j : Fin 3) (w : Phase × ℝ) :
    cartPartial (rellichComponent v η i) j w =
      cartPartial η j w * ((if i = 2 then cartGradSq v w else 0) -
        2 * cartPartial v 2 w * cartPartial v i w) +
      η w * ((if i = 2 then cartPartial (cartGradSq v) j w else 0) -
        (2 * cartPartial (cartPartial v 2) j w * cartPartial v i w +
          2 * cartPartial v 2 w * cartPartial (cartPartial v i) j w)) := by
  let A : (Phase × ℝ) → ℝ := fun x => if i = 2 then cartGradSq v x else 0
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  have hd (k : Fin 3) := (cartPartial_contDiff hv' k).differentiable (by norm_num) w
  have hA : DifferentiableAt ℝ A w := by
    unfold A
    split_ifs
    · exact (cartGradSq_contDiff hv').differentiable (by norm_num) w
    · exact differentiableAt_const 0
  have hA' : cartPartial A j w =
      (if i = 2 then cartPartial (cartGradSq v) j w else 0) := by
    by_cases h : i = 2 <;> simp [A, cartPartial, h]
  have hη' := (hη.differentiable (by norm_num) w).hasFDerivAt
  have h := (hη'.mul (hA.hasFDerivAt.sub
    (((hd 2).hasFDerivAt.const_mul 2).mul (hd i).hasFDerivAt))).fderiv
  have heval := congrArg (fun L : (Phase × ℝ) →L[ℝ] ℝ => L (cartAxis j)) h
  change cartPartial (rellichComponent v η i) j w = _ at heval
  rw [heval]
  change _ = cartPartial η j w * (A w - _) + _
  change fderiv ℝ A w (cartAxis j) = _ at hA'
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply,
    cartPartial] at hA' ⊢
  rw [hA']
  ring

/-- The cutoff Rellich identity in physical Cartesian coordinates. -/
theorem rellichComponent_divergence {v η : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hη : ContDiff ℝ 1 η) (w : Phase × ℝ) :
    (∑ i : Fin 3, cartPartial (rellichComponent v η i) i w) =
      cartPartial η 2 w * cartGradSq v w -
      2 * cartPartial v 2 w * (∑ i : Fin 3, cartPartial η i w * cartPartial v i w) -
      2 * η w * cartPartial v 2 w * cartLaplacian v w := by
  simp only [cartPartial_rellichComponent hv hη, cartLaplacian, Fin.sum_univ_three]
  norm_num
  rw [cartPartial_cartGradSq hv, Fin.sum_univ_three,
    cartPartial_comm hv 2 0 w, cartPartial_comm hv 2 1 w]
  ring

/-- Cartesian coordinates of a physical point. -/
noncomputable def cartCoordinates : Space →L[ℝ] Phase × ℝ :=
  let coord := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ)
  ((coord 0).prod (coord 1)).prod (coord 2)

@[simp] theorem cartCoordinates_apply (x : Space) : cartCoordinates x = ((x 0, x 1), x 2) :=
  rfl

theorem cartCoordinates_basisFun (i : Fin 3) :
    cartCoordinates (EuclideanSpace.basisFun (Fin 3) ℝ i) = cartAxis i := by
  fin_cases i <;> norm_num [cartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Each Cartesian directional derivative agrees with a physical coordinate derivative. -/
theorem cartPartial_eq_physical_fderiv {v : Phase × ℝ → ℝ}
    (hv : Differentiable ℝ v) (x : Space) (i : Fin 3) :
    cartPartial v i (cartCoordinates x) =
      fderiv ℝ (v ∘ cartCoordinates) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [cartPartial, fderiv_comp x (hv _) cartCoordinates.differentiableAt, comp_apply,
    cartCoordinates.fderiv, cartCoordinates_basisFun]

/-- The sum of the pure Cartesian second derivatives is the Euclidean Laplacian. -/
theorem cartLaplacian_eq_laplacian {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (x : Space) :
    cartLaplacian v (cartCoordinates x) = Δ (v ∘ cartCoordinates) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  unfold cartLaplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [cartPartial_cartPartial hv, cartCoordinates.iteratedFDeriv_comp_right hv x
    (i := 2) (by norm_num)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    cartCoordinates_basisFun]

end ABG4.Periodic
