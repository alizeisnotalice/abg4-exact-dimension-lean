module

public import ABG4.PhysicalPotentialCorrection
public import ABG4.RellichBrownianForcing
public import ABG4.RellichR42FourierDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel Filter Harmonic Set
open scoped Topology
open ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian

noncomputable section

/-- The unit inward normal of the site coordinates. -/
def r42Normal : Space := EuclideanSpace.basisFun (Fin 3) ℝ 2

def r42Horizontal : Space →L[ℝ] Ambient 2 :=
  rellichHorizontalPoint ∘L (ContinuousLinearMap.fst ℝ Phase ℝ) ∘L cartCoordinates

def r42Plate : Ambient 2 →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0,
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1, 0]

/-- The odd extension of the normalized pre-site potential in the flat ball. -/
def r42OddOld (D : Set Space) (o : Space) (t lam : ℝ) : Space → ℝ :=
  oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal)
    (oldSiteProfile D o t (t * lam))

/-- The normal derivative of the odd pre-site potential, evaluated on the plate. -/
def r42Alpha (Uo : Space → ℝ) (x : Ambient 2) : ℝ :=
  fderiv ℝ Uo (r42Plate x) r42Normal

/-- The shifted and scaled periodic perturbation used in the R42 paper. -/
def r42B (y : Space) : ℝ :=
  TaperedGenerator.scaledG (r42Horizontal y) (y 2) - y 2

def r42TaperedAlpha (Uo : Space → ℝ) (x : Ambient 2) : ℝ :=
  r42Alpha Uo x * TaperedGenerator.cutoff x

/-- The R42 residual with its physical normalization at a site with width
`t` and old central derivative `lam`. -/
def r42Residual (D E : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  normalizedPotential E (t * lam) (o + t • y) - r42OddOld D o t lam y -
    r42TaperedAlpha (r42OddOld D o t lam) (r42Horizontal y) * r42B y

private theorem iteratedFDeriv_line {f : Space → ℝ} {y : Space}
    (hf : ContDiffAt ℝ 2 f y) (e : Space) :
    iteratedFDeriv ℝ 2 f y ![e,e] = iteratedDeriv 2 (fun s : ℝ ↦ f (y + s • e)) 0 := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let g := fun u : Space ↦ f (y + u)
  have hg : ContDiffAt ℝ 2 g (L 0) := by
    rw [map_zero]
    have hh : ContDiffAt ℝ 2 f (y + (0 : Space)) := by simpa using hf
    exact hh.comp (0 : Space) (by fun_prop)
  obtain ⟨U, hU, hL0, hUg⟩ :=
    (show ContDiffWithinAt ℝ 2 g univ (L 0) from hg).contDiffOn' le_rfl (by simp)
  have hUg' : ContDiffOn ℝ 2 g U := by simpa using hUg
  have hL : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hUg' hU.uniqueDiffOn
    hL.uniqueDiffOn hL0 (i := 2) (by norm_num)
  rw [iteratedFDerivWithin_of_isOpen (n := 2) hL hL0,
    iteratedFDerivWithin_of_isOpen (n := 2) hU hL0] at h
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  change _ = iteratedFDeriv ℝ 2 (g ∘ L) 0 (fun _ => 1)
  rw [h]
  simp [L, g, iteratedFDeriv_comp_add_left, show (fun _ : Fin 2 => e) = ![e,e] by
    funext j; fin_cases j <;> rfl]

private theorem deriv_line {f : Space → ℝ} {y : Space}
    (hf : DifferentiableAt ℝ f y) (e : Space) :
    deriv (fun s : ℝ ↦ f (y + s • e)) 0 = fderiv ℝ f y e := by
  have h := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const e)
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0:ℝ) • e) := by simpa using hf.hasFDerivAt
  have hh : HasDerivAt (fun s : ℝ ↦ f (y + s • e)) ((fderiv ℝ f y) e) 0 := by
    convert hf'.comp_hasDerivAt (0 : ℝ) h using 1
    · rfl
    · simp
  exact hh.deriv

theorem laplacian_product {f g : Space → ℝ} {y : Space}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    (Δ (fun x ↦ f x * g x)) y =
      (Δ f) y * g y + f y * (Δ g) y +
        2 * ∑ i : Fin 3, fderiv ℝ f y (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_line (hf.mul hg), iteratedFDeriv_line hf, iteratedFDeriv_line hg]
  have hLine : ContDiffAt ℝ 2 (fun s : ℝ ↦ y + s • e i) 0 := by fun_prop
  have hf' : ContDiffAt ℝ 2 (fun s : ℝ ↦ f (y + s • e i)) 0 :=
    (show ContDiffAt ℝ 2 f (y + (0:ℝ) • e i) by simpa using hf).comp (0 : ℝ) hLine
  have hg' : ContDiffAt ℝ 2 (fun s : ℝ ↦ g (y + s • e i)) 0 :=
    (show ContDiffAt ℝ 2 g (y + (0:ℝ) • e i) by simpa using hg).comp (0 : ℝ) hLine
  rw [iteratedDeriv_fun_mul hf' hg']
  simp [Finset.sum_range_succ, iteratedDeriv_one, deriv_line (hf.differentiableAt (by norm_num)),
    deriv_line (hg.differentiableAt (by norm_num)), EuclideanSpace.basisFun_apply]
  simp only [e, EuclideanSpace.basisFun_apply]
  ring

private theorem r42ScaledPoint_eq (y : Space) :
    TaperedGenerator.scaledPoint (r42Horizontal y) (y 2) =
      (2 : ℝ) • r42Normal + TaperedGenerator.epsilon⁻¹ • y := by
  ext i
  fin_cases i <;>
    simp [TaperedGenerator.scaledPoint, r42Horizontal, r42Normal,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single, div_eq_inv_mul, add_comm]

theorem r42B_contDiff : ContDiff ℝ 2 r42B := by
  let z := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact (TaperedGenerator.scaledG_contDiff.comp
    (r42Horizontal.contDiff.prodMk z.contDiff)).sub z.contDiff

/-- The actual scaled perturbation retains the decay of the physical Fourier
gradient in the two horizontal directions. -/
theorem r42B_horizontal_derivative_bound (y : Space)
    (hz : -2 * TaperedGenerator.epsilon ≤ y 2) (i : Fin 2) :
    |fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤
      9 * Real.exp (-(y 2 / TaperedGenerator.epsilon + 2)) := by
  let z := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc
  let L : Space →L[ℝ] Space := TaperedGenerator.epsilon⁻¹ • ContinuousLinearMap.id ℝ Space
  let Q : Space → Space := fun x ↦ (2 : ℝ) • r42Normal + L x
  have hQ (x : Space) :
      Q x = TaperedGenerator.scaledPoint (r42Horizontal x) (x 2) := (r42ScaledPoint_eq x).symm
  have hy : (Q y) 2 = y 2 / TaperedGenerator.epsilon + 2 := by
    rw [hQ y]
    rfl
  have hε := TaperedGenerator.epsilon_pos
  have hz' : 0 ≤ (Q y) 2 := by
    rw [hy]
    apply le_of_sub_nonneg
    have h := (le_div_iff₀ hε).2 hz
    linarith only [h]
  have hdq : HasFDerivAt Q L y := L.hasFDerivAt.const_add _
  have hG := physicalG_harmonic (Q y) (mem_univ _)
  have hf := ((hG.1.differentiableAt (by norm_num)).hasFDerivAt.comp y hdq).const_mul TaperedGenerator.epsilon
  have heq : r42B = (fun x ↦ TaperedGenerator.epsilon * (physicalG ∘ Q) x) - (z : Space → ℝ) := by
    funext x
    change r42B x = TaperedGenerator.epsilon * physicalG (Q x) - z x
    rw [hQ x]
    rfl
  have hz0 : z e = 0 := by
    fin_cases i <;> norm_num [z, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [heq, (hf.sub z.hasFDerivAt).fderiv]
  change |TaperedGenerator.epsilon * fderiv ℝ physicalG (Q y) (L e) - z e| ≤ _
  rw [hz0, sub_zero]
  have hLe : L e = TaperedGenerator.epsilon⁻¹ • e := rfl
  rw [hLe, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [← hy]
  exact physicalG_horizontal_derivative_bound (Q y) hz' i

theorem r42B_harmonic (y : Space) : (Δ r42B) y = 0 := by
  let z := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2
  let F := fun x : Space ↦ physicalG ((2 : ℝ) • r42Normal + TaperedGenerator.epsilon⁻¹ • x)
  have hG := physicalG_harmonic (TaperedGenerator.scaledPoint (r42Horizontal y) (y 2))
    (mem_univ _)
  have hF : ContDiffAt ℝ 2 F y := by
    have hh := hG.1
    rw [r42ScaledPoint_eq] at hh
    have hsite : ContDiffAt ℝ 2 (fun x : Space ↦ (2 : ℝ) • r42Normal + TaperedGenerator.epsilon⁻¹ • x) y := by
      fun_prop
    exact hh.comp y hsite
  have he : r42B = TaperedGenerator.epsilon • F - z := by
    funext x
    simp only [r42B, TaperedGenerator.scaledG, r42ScaledPoint_eq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, F]
    rfl
  rw [he]
  have hF' : ContDiffAt ℝ 2 (TaperedGenerator.epsilon • F) y := by
    change ContDiffAt ℝ 2 (fun x ↦ TaperedGenerator.epsilon • F x) y
    exact hF.const_smul _
  have hz' : ContDiffAt ℝ 2 (z : Space → ℝ) y := z.contDiff.contDiffAt
  rw [hF'.laplacian_sub hz', laplacian_smul _ hF]
  change TaperedGenerator.epsilon * (Δ F) y - (Δ (z : Space → ℝ)) y = _
  have hF₀ : (Δ F) y = 0 := by
    change (Δ (fun x : Space ↦ physicalG ((2 : ℝ) • r42Normal +
      TaperedGenerator.epsilon⁻¹ • x))) y = 0
    rw [laplacian_comp_site_dilation (f := physicalG) _ _ (inv_ne_zero TaperedGenerator.epsilon_pos.ne'),
      ← r42ScaledPoint_eq, hG.2.self_of_nhds]
    simp
  rw [hF₀]
  have hz : (Δ (z : Space → ℝ)) y = 0 := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    have hfz : fderiv ℝ (z : Space → ℝ) = fun _ ↦ z := funext fun _ ↦ z.fderiv
    have hff : fderiv ℝ (fun _ : Space ↦ z) y = 0 := fderiv_const_apply z
    simp only [iteratedFDeriv_two_apply, hfz, hff, zero_apply, Finset.sum_const_zero]
  simp only [hz, mul_zero, sub_zero]

theorem r42OddOld_harmonic {D : Set Space} {o : Space} {t lam : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74 / 100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o))) :
    HarmonicOnNhd (r42OddOld D o t lam) (Metric.ball 0 (74 / 100)) ∧
      ContDiffOn ℝ ∞ (r42OddOld D o t lam) (Metric.ball 0 (74 / 100)) := by
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  exact harmonicOnNhd_contDiffOn_oddHalfBallData (by norm_num)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2) hc h0 hz hs hl

private theorem r42Alpha_contDiffAt {Uo : Space → ℝ} {x : Ambient 2}
    (h : ContDiffAt ℝ 3 Uo (r42Plate x)) : ContDiffAt ℝ 2 (r42Alpha Uo) x := by
  have h' : ContDiffAt ℝ 2 (fderiv ℝ Uo) (r42Plate x) := h.fderiv_right (by norm_num)
  exact (h'.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const

private theorem r42Horizontal_basis_two :
    r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  ext i
  fin_cases i <;> norm_num [r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private theorem r42Plate_horizontal_basis (i : Fin 2) :
    r42Plate (r42Horizontal (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)) =
      EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [r42Plate, r42Horizontal, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Each coordinate derivative of the old normalized plate coefficient
satisfies the (2^{30}) R42 bound on radius .47. -/
theorem r42Alpha_horizontal_derivative_bound {D : Set Space} {o y : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) (hy : ‖r42Plate (r42Horizontal y)‖ ≤ 47 / 100) (i : Fin 2) :
    |fderiv ℝ (r42Alpha (r42OddOld D o t lam) ∘ r42Horizontal) y
      (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)| ≤ (2 : ℝ)^30 := by
  let x := r42Plate (r42Horizontal y)
  let U := r42OddOld D o t lam
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative hn ht hlam hRight hc h0 hz hs hl
  have h2 : ‖iteratedFDeriv ℝ 2 U x‖ ≤ (168 * 256 * 16^2 : ℝ) :=
    norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 hn hc h0 hz hs hl hNorm hy (by norm_num)
  have hS := (r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry).2
  have hx : x ∈ Metric.ball 0 (74/100 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hy.trans_lt (by norm_num)
  have hAt : ContDiffAt ℝ 3 U x :=
    ((hS x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  let L := r42Plate ∘L r42Horizontal
  have hfd : DifferentiableAt ℝ (fderiv ℝ U) x :=
    (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq :
      fderiv ℝ (r42Alpha U ∘ r42Horizontal) y e =
        iteratedFDeriv ℝ 2 U x ![e, r42Normal] := by
    have hc' := (hfd.hasFDerivAt.comp y L.hasFDerivAt).clm_apply
      (hasFDerivAt_const (x := y) r42Normal)
    change fderiv ℝ (fun z ↦ ((fderiv ℝ U ∘ (L : Space → Space)) z) r42Normal) y e = _
    rw [hc'.fderiv, iteratedFDeriv_two_apply]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add, add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (fderiv ℝ (fderiv ℝ U) x (r42Plate (r42Horizontal e))) r42Normal = _
    rw [r42Plate_horizontal_basis]
  rw [heq, ← Real.norm_eq_abs]
  have hnprod : (∏ j : Fin 2, ‖(![e, r42Normal] : Fin 2 → Space) j‖) = 1 := by
    simp [Fin.prod_univ_two, hn, e]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 U x‖ * ∏ j : Fin 2, ‖(![e, r42Normal] : Fin 2 → Space) j‖ :=
      (iteratedFDeriv ℝ 2 U x).le_opNorm _
    _ ≤ (2 : ℝ)^30 := by rw [hnprod, mul_one]; exact h2.trans (by norm_num)

/-- The actual normalized post-site residual has exactly the two forcing
terms in R42 on the common flat-ball comparison window. -/
theorem laplacian_r42Residual {D E : Set Space} {o y : Space} {t lam : ℝ} {H : ℝ}
    (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    (hLower : ∀ p ∈ E, -H ≤ planarHeight p) (ht : t ≠ 0) (hy : o + t • y ∈ E)
    (hOld : HarmonicOnNhd (r42OddOld D o t lam) (Metric.ball 0 (74 / 100)))
    (hyB : y ∈ Metric.ball 0 (74 / 100))
    (hPlate : ContDiffAt ℝ 3 (r42OddOld D o t lam) (r42Plate (r42Horizontal y))) :
    let A := r42TaperedAlpha (r42OddOld D o t lam) ∘ r42Horizontal
    (Δ (r42Residual D E o t lam)) y =
      -(Δ A) y * r42B y -
        2 * ∑ i : Fin 2, fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
          fderiv ℝ r42B y (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) := by
  let V := fun x : Space ↦ normalizedPotential E (t * lam) (o + t • x)
  let U := r42OddOld D o t lam
  let a := r42TaperedAlpha U
  let A := a ∘ r42Horizontal
  change (Δ ((V - U) - fun x ↦ A x * r42B x)) y = -(Δ A) y * r42B y - _
  have hV : ContDiffAt ℝ 2 V y := by
    have h' := (((Harmonic.contDiffOn_planarFluxPotential hE hUpper hLower).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)).div_const (t * lam) (o + t • y) hy).contDiffAt (hE.mem_nhds hy)
    have hsite : ContDiffAt ℝ 2 (fun x : Space ↦ o + t • x) y := by fun_prop
    exact h'.comp y hsite
  have hA' : ContDiffAt ℝ 2 a (r42Horizontal y) :=
    (r42Alpha_contDiffAt hPlate).mul TaperedGenerator.cutoff_contDiff.contDiffAt
  have hA : ContDiffAt ℝ 2 A y := hA'.comp y r42Horizontal.contDiff.contDiffAt
  have hB := r42B_contDiff.contDiffAt (x := y)
  have hU := hOld y hyB
  have hU' : ContDiffAt ℝ 2 U y := hU.1
  have hUV : ContDiffAt ℝ 2 (V - U) y := hV.sub hU'
  have hΔU : (Δ U) y = 0 := hU.2.self_of_nhds
  have hΔV : (Δ V) y = 0 := by
    change (Δ (fun x : Space ↦ normalizedPotential E (t * lam) (o + t • x))) y = 0
    exact (laplacian_comp_site_dilation (f := normalizedPotential E (t * lam)) o y ht).trans
      (by rw [laplacian_normalizedPotential hE hUpper hLower (t * lam) hy, mul_zero])
  rw [hUV.laplacian_sub (hA.mul hB), hV.laplacian_sub hU', hΔU, hΔV,
    laplacian_product hA hB, r42B_harmonic]
  have hA2 : fderiv ℝ A y (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    rw [fderiv_comp y (hA'.differentiableAt (by norm_num)) r42Horizontal.differentiableAt,
      ContinuousLinearMap.comp_apply, r42Horizontal.fderiv, r42Horizontal_basis_two, map_zero]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, hA2, mul_zero, zero_sub,
    show (Fin.castSucc (0 : Fin 2)) = (0 : Fin 3) by rfl,
    show (Fin.castSucc (1 : Fin 2)) = (1 : Fin 3) by rfl]
  change _ = -(Δ A) y * r42B y - 2 * (_ + _)
  ring

#print axioms r42B_horizontal_derivative_bound
#print axioms r42B_harmonic
#print axioms r42OddOld_harmonic
#print axioms r42Alpha_horizontal_derivative_bound
#print axioms laplacian_r42Residual

end

end ABG4.Periodic
