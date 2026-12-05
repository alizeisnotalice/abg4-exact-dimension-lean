module

public import ABG4.RellichR42FullForcing

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open ContinuousLinearMap Filter Harmonic InnerProductSpace Metric Set
open scoped ContDiff Topology

noncomputable section

/-- Cartesian site coordinates above a point of the old plate. -/
def r42TracePoint (x : Ambient 2) (z : ℝ) : Space := r42Plate x + z • r42Normal

@[simp] theorem r42TracePoint_zero (x : Ambient 2) : r42TracePoint x 0 = r42Plate x := by
  simp [r42TracePoint]

@[simp] theorem r42TracePoint_cartesian (p : Phase) (z : ℝ) :
    r42TracePoint (rellichHorizontalPoint p) z = rellichCartesianPoint (p,z) := by
  ext i
  fin_cases i <;>
    norm_num [r42TracePoint, r42Plate, rellichHorizontalPoint, r42Normal, rellichCartesianPoint,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single]

theorem r42TracePoint_norm_sq (x : Ambient 2) (z : ℝ) :
    ‖r42TracePoint x z‖^2 = ‖x‖^2 + z^2 := by
  have h (i : Fin 3) : (r42TracePoint x z) i = ![x 0, x 1,z] i := by
    fin_cases i <;>
      norm_num [r42TracePoint, r42Plate, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· ^ 2) (h 0))
    (congrArg (· ^ 2) (h 1))) (congrArg (· ^ 2) (h 2))

@[simp] theorem r42Plate_norm (x : Ambient 2) : ‖r42Plate x‖ = ‖x‖ := by
  have h := r42TracePoint_norm_sq x 0
  simp only [r42TracePoint_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

@[simp] theorem r42Plate_height (x : Ambient 2) : plateHeight r42Normal (r42Plate x) = 0 := by
  rw [plateHeight, innerSL_apply_apply, real_inner_comm]
  simp [r42Normal, r42Plate, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

theorem r42TracePoint_norm_le_of_abs_le {x : Ambient 2} {s z : ℝ} (h : |s| ≤ |z|) :
    ‖r42TracePoint x s‖ ≤ ‖r42TracePoint x z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [r42TracePoint_norm_sq, r42TracePoint_norm_sq]
  exact add_le_add_right (by simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h) _

private theorem r42TracePoint_hasDerivAt (x : Ambient 2) (z : ℝ) :
    HasDerivAt (r42TracePoint x) r42Normal z := by
  unfold r42TracePoint
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id z).smul_const r42Normal).const_add (r42Plate x)

@[simp] theorem r42Normal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem norm_hessian_apply_le {U : Space → ℝ} (y v w : Space) :
    ‖fderiv ℝ (fderiv ℝ U) y v w‖ ≤ ‖iteratedFDeriv ℝ 2 U y‖ * ‖v‖ * ‖w‖ := by
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using
    (iteratedFDeriv ℝ 2 U y).le_opNorm ![v,w]

/-- The normalized old potential vanishes on the plate and has uniformly bounded
second and third derivatives on the closed radius-0.47 ball. -/
theorem r42_old_trace_regular {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) :
    let U := r42OddOld D o t lam
    (∀ x, U (r42Plate x) = 0) ∧
    ∀ y, ‖y‖ ≤ 47/100 → ContDiffAt ℝ 3 U y ∧
      ‖iteratedFDeriv ℝ 2 U y‖ ≤ (2 : ℝ)^24 ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ (2 : ℝ)^28 := by
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative r42Normal_norm ht hlam hRight hc h0 hz hs hl
  have hS := (r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry).2
  refine ⟨fun x ↦ ?_, fun y hy ↦ ?_⟩
  · rw [r42OddOld, oddHalfBallData, r42Plate_height, ite_eq_left le_rfl]
    exact hz _ (r42Plate_height x)
  · have hy' : y ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hy.trans_lt (by norm_num)
    refine ⟨((hS y hy').contDiffAt (isOpen_ball.mem_nhds hy')).of_le (by simp), ?_, ?_⟩
    · exact (norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 r42Normal_norm hc h0 hz hs hl
        hNorm hy (by norm_num : 2 ≤ 3)).trans (by norm_num)
    · exact (norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 r42Normal_norm hc h0 hz hs hl
        hNorm hy (by norm_num : 3 ≤ 3)).trans (by norm_num)

private theorem norm_sub_le_of_vertical_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f f' : ℝ → G} {z C : ℝ}
    (hf : ∀ s ∈ uIcc 0 z, HasDerivAt f (f' s) s)
    (hC : ∀ s ∈ uIcc 0 z, ‖f' s‖ ≤ C) : ‖f z - f 0‖ ≤ C * |z| := by
  simpa [Real.norm_eq_abs] using
    (convex_uIcc (𝕜 := ℝ) 0 z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) hC (left_mem_uIcc) (right_mem_uIcc)

private theorem uIcc_zero_abs_le {s z : ℝ} (hs : s ∈ uIcc 0 z) : |s| ≤ |z| := by
  apply abs_le.mpr
  have h0 : (0 : ℝ) ∈ Icc (-|z|) |z| := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  exact uIcc_subset_Icc h0 (abs_le.mp le_rfl) hs

private theorem norm_vertical_taylor {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f f' f'' : ℝ → G} {z C : ℝ} (hC₀ : 0 ≤ C)
    (hf : ∀ s ∈ uIcc 0 z, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ uIcc 0 z, HasDerivAt f' (f'' s) s)
    (hC : ∀ s ∈ uIcc 0 z, ‖f'' s‖ ≤ C) : ‖f z - f 0 - z • f' 0‖ ≤ C * |z|^2 := by
  have hsub (s : ℝ) (hs : s ∈ uIcc 0 z) : uIcc 0 s ⊆ uIcc 0 z := by
    rw [uIcc, uIcc]
    exact uIcc_subset_Icc (left_mem_uIcc (a := (0 : ℝ)) (b := z)) hs
  have hbound (s : ℝ) (hs : s ∈ uIcc 0 z) : ‖f' s - f' 0‖ ≤ C * |z| :=
    (norm_sub_le_of_vertical_deriv (fun q hq ↦ hf' q (hsub s hs hq))
      (fun q hq ↦ hC q (hsub s hs hq))).trans
        (mul_le_mul_of_nonneg_left (uIcc_zero_abs_le hs) hC₀)
  have hder (s : ℝ) (hs : s ∈ uIcc 0 z) :
      HasDerivAt (fun q ↦ f q - q • f' 0) (f' s - f' 0) s := by
    change HasDerivAt (f - (fun q ↦ q • f' 0)) (f' s - f' 0) s
    simpa only [id_eq, one_smul] using (hf s hs).sub ((hasDerivAt_id s).smul_const (f' 0))
  simpa only [zero_smul, sub_zero, sub_right_comm (f z), pow_two, mul_assoc] using
    norm_sub_le_of_vertical_deriv hder hbound

private theorem old_plate_fderiv_zero {U : Space → ℝ} {x : Ambient 2}
    (hU : DifferentiableAt ℝ U (r42Plate x)) (hZero : ∀ q, U (r42Plate q) = 0) :
    (fderiv ℝ U (r42Plate x)).comp r42Plate = 0 := by
  have hc := fderiv_comp x hU r42Plate.differentiableAt
  rw [r42Plate.fderiv] at hc
  rw [← hc]
  have h : U ∘ (r42Plate : Ambient 2 → Space) = fun _ ↦ 0 := funext hZero
  rw [h, fderiv_const_apply]

private theorem r42Alpha_hasFDerivAt {U : Space → ℝ} {x : Ambient 2}
    (hU : ContDiffAt ℝ 3 U (r42Plate x)) :
    HasFDerivAt (r42Alpha U)
      (((fderiv ℝ (fderiv ℝ U) (r42Plate x)).flip r42Normal).comp r42Plate) x := by
  have hd := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hd.hasFDerivAt.comp x r42Plate.hasFDerivAt).clm_apply
    (hasFDerivAt_const (x := x) r42Normal)
  have heq : (fderiv ℝ U ∘ ⇑r42Plate) x ∘L 0 +
      (fderiv ℝ (fderiv ℝ U) (r42Plate x) ∘L r42Plate).flip r42Normal =
        ((fderiv ℝ (fderiv ℝ U) (r42Plate x)).flip r42Normal).comp r42Plate := by
    ext d
    simp
  rw [heq] at h
  exact h

private theorem hasDerivAt_tracePoint_fderiv_apply {U : Space → ℝ} {x : Ambient 2} {s : ℝ}
    (hU : ContDiffAt ℝ 3 U (r42TracePoint x s)) (v : Space) :
    HasDerivAt (fun q ↦ fderiv ℝ U (r42TracePoint x q) v)
      (iteratedFDeriv ℝ 2 U (r42TracePoint x s) ![r42Normal,v]) s := by
  have hd := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (x := r42TracePoint x s) v)
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using
    hp.comp_hasDerivAt s (r42TracePoint_hasDerivAt x s)

private theorem hasDerivAt_tracePoint_iteratedFDeriv_two_apply {U : Space → ℝ} {x : Ambient 2} {s : ℝ}
    (hU : ContDiffAt ℝ 3 U (r42TracePoint x s)) (v : Space) :
    HasDerivAt (fun q ↦ iteratedFDeriv ℝ 2 U (r42TracePoint x q) ![r42Normal,v])
      (iteratedFDeriv ℝ 3 U (r42TracePoint x s) ![r42Normal,r42Normal,v]) s := by
  have hd := hU.differentiableAt_iteratedFDeriv (m := 2) (by norm_num)
  have hp := hd.hasFDerivAt.continuousMultilinear_apply_const ![r42Normal,v]
  convert hp.comp_hasDerivAt s (r42TracePoint_hasDerivAt x s) using 1
  · rfl
  · exact iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := U) (x := r42TracePoint x s)
      (n := 2) ![r42Normal,r42Normal,v]

/-- Pointwise vertical Taylor bounds. The horizontal estimate is an operator norm,
so it applies to all horizontal directions at once. -/
theorem r42_trace_taylor_of_derivative_bounds {U : Space → ℝ} {x : Ambient 2} {z : ℝ}
    (hZero : ∀ q, U (r42Plate q) = 0)
    (hReg : ∀ y, ‖y‖ ≤ 47/100 → ContDiffAt ℝ 3 U y ∧
      ‖iteratedFDeriv ℝ 2 U y‖ ≤ (2 : ℝ)^24 ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ (2 : ℝ)^28)
    (hz : ‖r42TracePoint x z‖ ≤ 47/100) :
    |U (r42TracePoint x z) - r42Alpha U x * z| ≤ (2 : ℝ)^24 * |z|^2 ∧
    ‖(fderiv ℝ U (r42TracePoint x z)).comp r42Plate - z • fderiv ℝ (r42Alpha U) x‖ ≤
      (2 : ℝ)^28 * |z|^2 ∧
    |fderiv ℝ U (r42TracePoint x z) r42Normal - r42Alpha U x| ≤ (2 : ℝ)^24 * |z| := by
  have hR (s : ℝ) (hs : s ∈ uIcc 0 z) :=
    hReg _ ((r42TracePoint_norm_le_of_abs_le (uIcc_zero_abs_le hs)).trans hz)
  have hPlate : ContDiffAt ℝ 3 U (r42Plate x) := by
    simpa only [r42TracePoint_zero] using (hR 0 left_mem_uIcc).1
  have h2 (v : Space) (s : ℝ) (hs : s ∈ uIcc 0 z) :
      ‖iteratedFDeriv ℝ 2 U (r42TracePoint x s) ![r42Normal,v]‖ ≤ (2 : ℝ)^24 * ‖v‖ := by
    have h := (iteratedFDeriv ℝ 2 U (r42TracePoint x s)).le_opNorm ![r42Normal,v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, r42Normal_norm,
      one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hR s hs).2.1 (norm_nonneg _))
  have h3 (v : Space) (s : ℝ) (hs : s ∈ uIcc 0 z) :
      ‖iteratedFDeriv ℝ 3 U (r42TracePoint x s) ![r42Normal,r42Normal,v]‖ ≤
        (2 : ℝ)^28 * ‖v‖ := by
    have h := (iteratedFDeriv ℝ 3 U (r42TracePoint x s)).le_opNorm ![r42Normal,r42Normal,v]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, r42Normal_norm, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hR s hs).2.2 (norm_nonneg _))
  have hN (s : ℝ) (hs : s ∈ uIcc 0 z) :=
    hasDerivAt_tracePoint_fderiv_apply (hR s hs).1 r42Normal
  refine ⟨?_, ?_, ?_⟩
  · have hU (s : ℝ) (hs : s ∈ uIcc 0 z) :
        HasDerivAt (fun q ↦ U (r42TracePoint x q))
          (fderiv ℝ U (r42TracePoint x s) r42Normal) s :=
      ((hR s hs).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        (r42TracePoint_hasDerivAt x s)
    simpa [hZero, r42Alpha, Real.norm_eq_abs, smul_eq_mul, mul_comm z] using
      norm_vertical_taylor (by positivity : (0 : ℝ) ≤ 2^24) hU hN
        (fun s hs ↦ by simpa only [r42Normal_norm, mul_one] using h2 r42Normal s hs)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro d
    have hTaylor := norm_vertical_taylor (by positivity : (0 : ℝ) ≤ 2^28 * ‖r42Plate d‖)
      (fun s hs ↦ hasDerivAt_tracePoint_fderiv_apply (hR s hs).1 (r42Plate d))
      (fun s hs ↦ hasDerivAt_tracePoint_iteratedFDeriv_two_apply (hR s hs).1 (r42Plate d))
      (h3 (r42Plate d))
    have h0 := DFunLike.congr_fun (old_plate_fderiv_zero
      (hPlate.differentiableAt (by norm_num)) hZero) d
    simp only [comp_apply, zero_apply] at h0
    have hα := DFunLike.congr_fun (r42Alpha_hasFDerivAt hPlate).fderiv d
    simp only [comp_apply, flip_apply] at hα
    have hα' : iteratedFDeriv ℝ 2 U (r42Plate x) ![r42Normal,r42Plate d] =
        fderiv ℝ (r42Alpha U) x d := by
      rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hα]
      exact (hPlate.isSymmSndFDerivAt (by simp; norm_num)).eq _ _
    rw [r42TracePoint_zero, h0, sub_zero, hα', r42Plate_norm,
      mul_right_comm _ ‖d‖] at hTaylor
    simpa only [sub_apply, comp_apply, smul_apply] using hTaylor
  · simpa [r42Alpha, Real.norm_eq_abs] using norm_sub_le_of_vertical_deriv hN
      (fun s hs ↦ by simpa only [r42Normal_norm, mul_one] using h2 r42Normal s hs)

/-- The Taylor bounds for the actual old normalized profile used in R42. -/
theorem r42_old_trace_taylor {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) {x : Ambient 2} {z : ℝ} (hz : ‖r42TracePoint x z‖ ≤ 47/100) :
    let U := r42OddOld D o t lam
    |U (r42TracePoint x z) - r42Alpha U x * z| ≤ (2 : ℝ)^24 * |z|^2 ∧
    ‖(fderiv ℝ U (r42TracePoint x z)).comp r42Plate - z • fderiv ℝ (r42Alpha U) x‖ ≤
      (2 : ℝ)^28 * |z|^2 ∧
    |fderiv ℝ U (r42TracePoint x z) r42Normal - r42Alpha U x| ≤ (2 : ℝ)^24 * |z| := by
  obtain ⟨hZ, hReg⟩ := r42_old_trace_regular hD hUpper hLower hCont ht hlam hOldGeometry hRight
  exact r42_trace_taylor_of_derivative_bounds hZ hReg hz

/-- The smooth-root trace expression and its chain-rule bound, in Euclidean
horizontal coordinates. The pointwise hypotheses use the literal R42 strip
and a unit slope limit. -/
theorem r42_smooth_old_trace_budget {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) {P : Ambient 2 → ℝ} {x : Ambient 2}
    (hP : DifferentiableAt ℝ P x) (hDepth : P x ∈ Icc (-2 * epsilon) 0)
    (hSlope : ‖fderiv ℝ P x‖ ≤ 1) (hRadius : ‖r42TracePoint x (P x)‖ ≤ 47/100) :
    let U := r42OddOld D o t lam
    let g := fun q ↦ r42Alpha U q * P q - U (r42TracePoint q (P q))
    |g x| ≤ (2 : ℝ)^32 * epsilon^2 ∧
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (2 : ℝ)^33 * epsilon := by
  let U := r42OddOld D o t lam
  let α := r42Alpha U
  let z := P x
  let y := r42TracePoint x z
  let g := fun q ↦ α q * P q - U (r42TracePoint q (P q))
  change |g x| ≤ _ ∧ DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ _
  obtain ⟨hZ, hReg⟩ := r42_old_trace_regular hD hUpper hLower hCont ht hlam hOldGeometry hRight
  obtain ⟨hV, hX, hN⟩ := r42_trace_taylor_of_derivative_bounds hZ hReg hRadius
  have hR₀ : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := z) (by simp)).trans hRadius
  have hAz := r42Alpha_hasFDerivAt (hReg _ hR₀).1
  have hL : HasFDerivAt (fun q ↦ r42TracePoint q (P q))
      (r42Plate + (fderiv ℝ P x).smulRight r42Normal) x := by
    exact r42Plate.hasFDerivAt.add (hP.hasFDerivAt.smul_const r42Normal)
  have hSub := (hAz.differentiableAt.hasFDerivAt.mul hP.hasFDerivAt).sub
    (((hReg _ hRadius).1.differentiableAt (by norm_num)).hasFDerivAt.comp x hL)
  have hg : DifferentiableAt ℝ g x := hSub.differentiableAt
  have hgDeriv : fderiv ℝ g x =
      -((fderiv ℝ U y).comp r42Plate - z • fderiv ℝ α x) -
        (fderiv ℝ U y r42Normal - α x) • fderiv ℝ P x := by
    rw [show fderiv ℝ g x = _ from hSub.fderiv]
    ext d
    simp only [sub_apply, neg_apply, add_apply, smul_apply, comp_apply, smulRight_apply,
      map_add, map_smul, smul_eq_mul, z, y, α]
    ring
  have hDepth' : |z| ≤ 2 * epsilon := by
    rw [abs_of_nonpos hDepth.2]
    linarith only [hDepth.1]
  have hDepthSq : |z|^2 ≤ (2 * epsilon)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) epsilon_pos.le)).mpr hDepth'
  have heps : epsilon ≤ 1 := by norm_num [epsilon, Certificate.eps]
  refine ⟨?_, hg, ?_⟩
  · dsimp only [g]
    rw [abs_sub_comm]
    calc
      _ ≤ (2 : ℝ)^24 * |z|^2 := hV
      _ ≤ (2 : ℝ)^24 * (2 * epsilon)^2 := mul_le_mul_of_nonneg_left hDepthSq (by positivity)
      _ = (2 : ℝ)^26 * epsilon^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [hgDeriv]
    calc
      _ ≤ ‖-((fderiv ℝ U y).comp r42Plate - z • fderiv ℝ α x)‖ +
          ‖(fderiv ℝ U y r42Normal - α x) • fderiv ℝ P x‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ)^28 * |z|^2 + (2 : ℝ)^24 * |z| := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        exact add_le_add hX ((mul_le_of_le_one_right (abs_nonneg _) hSlope).trans hN)
      _ ≤ (2 : ℝ)^28 * (2 * epsilon)^2 + (2 : ℝ)^24 * (2 * epsilon) := by
        gcongr
      _ ≤ _ := by nlinarith [sq_nonneg epsilon, mul_le_mul_of_nonneg_left heps epsilon_pos.le]

@[simp] theorem r42TracePoint_horizontal (x : Ambient 2) (z : ℝ) :
    r42Horizontal (r42TracePoint x z) = x := by
  ext i
  fin_cases i <;>
    norm_num [r42Horizontal, r42TracePoint, r42Plate, r42Normal, rellichHorizontalPoint,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single]

@[simp] theorem r42TracePoint_normal (x : Ambient 2) (z : ℝ) :
    r42TracePoint x z 2 = z := by
  norm_num [r42TracePoint, r42Plate, r42Normal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

theorem r42Alpha_fderiv_norm_le {U : Space → ℝ} {x : Ambient 2}
    (hU : ContDiffAt ℝ 3 U (r42Plate x)) :
    ‖fderiv ℝ (r42Alpha U) x‖ ≤ ‖iteratedFDeriv ℝ 2 U (r42Plate x)‖ := by
  rw [(r42Alpha_hasFDerivAt hU).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro d
  rw [comp_apply, flip_apply]
  simpa only [r42Plate_norm, r42Normal_norm, mul_one] using
    norm_hessian_apply_le (U := U) (r42Plate x) (r42Plate d) r42Normal

/-- The actual old coefficient has absolute value at most 128 throughout
its closed radius-0.47 plate window. -/
theorem r42Alpha_abs_le_at_47_100 {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) {x : Ambient 2} (hx : ‖r42Plate x‖ ≤ 47/100) :
    |r42Alpha (r42OddOld D o t lam) x| ≤ 128 := by
  let U := r42OddOld D o t lam
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative r42Normal_norm ht hlam hRight hc h0 hz hs hl
  have hUpperBound := (oddHalfBallData_normal_bounds_at_47_100_and_355_1000
    r42Normal_norm hc h0 hz hs hl hNorm).1 (r42Plate x) hx (r42Plate_height x)
  have hS := (r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry).2
  have hp : r42Plate x ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_lt (by norm_num)
  have hU : DifferentiableAt ℝ U (r42TracePoint x 0) := by
    rw [r42TracePoint_zero]
    exact ((hS _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hDeriv : HasDerivAt (U ∘ r42TracePoint x) (r42Alpha U x) 0 := by
    simpa only [r42TracePoint_zero, r42Alpha] using
      hU.hasFDerivAt.comp_hasDerivAt 0 (r42TracePoint_hasDerivAt x 0)
  have hz₀ : U (r42TracePoint x 0) = 0 := by
    dsimp only [U]
    rw [r42TracePoint_zero, r42OddOld, oddHalfBallData, r42Plate_height, ite_eq_left le_rfl]
    exact hz _ (r42Plate_height x)
  have hNonneg : 0 ≤ r42Alpha U x := by
    apply ge_of_tendsto hDeriv.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hPlate : (0 : ℝ) ≤ plateHeight r42Normal (r42TracePoint x s) := by
      rw [r42TracePoint, map_add, map_smul, r42Plate_height, zero_add, plateHeight_apply,
        real_inner_self_eq_norm_sq, r42Normal_norm]
      simpa using hs'.le
    have hPos : 0 ≤ U (r42TracePoint x s) := by
      dsimp only [U]
      rw [r42OddOld, oddHalfBallData, ite_eq_left hPlate]
      exact h0 _
    simpa only [Function.comp_apply, zero_add, hz₀, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hs'.le) hPos
  rw [abs_of_nonneg hNonneg, ← hDeriv.deriv]
  exact hUpperBound

/-- On the smooth tapered zero, the negative comparison field is precisely
`α Pχ − Uo(x,Pχ)`. -/
theorem r42_comparisonField_on_taperRoot {D : Set Space} {o : Space} {t lam : ℝ}
    {T : Phase → ℝ} (d : PeriodicGraphData T) (x : Ambient 2) :
    -r42ComparisonField D o t lam (r42TracePoint x (taperRoot d x)) =
      r42Alpha (r42OddOld D o t lam) x * taperRoot d x -
        r42OddOld D o t lam (r42TracePoint x (taperRoot d x)) := by
  have hRoot := (taperRoot_spec d x).2
  unfold field at hRoot
  simp only [r42ComparisonField, r42TaperedAlpha, r42B,
    r42TracePoint_horizontal, r42TracePoint_normal]
  linear_combination -(r42Alpha (r42OddOld D o t lam) x) * hRoot

/-- The smooth graph budget stated directly on the comparison field and the
actual smooth zero of the tapered generator. -/
theorem r42_smooth_comparison_trace_budget {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T) {x : Ambient 2}
    (hSlope : ‖fderiv ℝ (taperRoot d) x‖ ≤ 4/5)
    (hRadius : ‖r42TracePoint x (taperRoot d x)‖ ≤ 47/100) :
    let g := fun q ↦ -r42ComparisonField D o t lam (r42TracePoint q (taperRoot d q))
    |g x| ≤ (2 : ℝ)^32 * epsilon^2 ∧
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (2 : ℝ)^33 * epsilon := by
  simp only [r42_comparisonField_on_taperRoot]
  exact r42_smooth_old_trace_budget hD hUpper hLower hCont ht hlam hOldGeometry hRight
    ((taperRoot_contDiff d hT).differentiable (by norm_num) x) (taperRoot_depth d x)
    (hSlope.trans (by norm_num)) hRadius

#print axioms r42_old_trace_regular
#print axioms r42_trace_taylor_of_derivative_bounds
#print axioms r42_old_trace_taylor
#print axioms r42_smooth_old_trace_budget
#print axioms r42Alpha_fderiv_norm_le
#print axioms r42Alpha_abs_le_at_47_100
#print axioms r42_smooth_comparison_trace_budget

end

end ABG4.Periodic
