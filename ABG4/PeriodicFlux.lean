module

public import ABG4.PeriodicFluxTop
public import ABG4.PeriodicFluxMeasure
public import ABG4.PeriodicFluxFields
public import ABG4.MovingGraphIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalization of the two fluxes through a periodic zero graph

The gradient flux and the Rellich flux give the two exact period means.
The resulting cancellation identifies the compensated entropy with the
physical signed entropy.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter MeasureTheory Real Set
open scoped ContDiff Gradient Interval Topology

noncomputable section

private theorem graph_derivative {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (p v : Phase) :
    directional (v, (0 : ℝ)) p (T p) +
      fderiv ℝ T p v * vertical p (T p) = 0 := by
  let F : Phase × ℝ → ℝ := fun w ↦ G w.1 w.2
  let L := fderiv ℝ F (p, T p)
  let A := fderiv ℝ T p
  have hPair : HasFDerivAt (fun q : Phase ↦ (q,T q))
      ((ContinuousLinearMap.id ℝ Phase).prod A) p :=
    (hasFDerivAt_id p).prodMk (hT.differentiable (by norm_num) p).hasFDerivAt
  have hF : HasFDerivAt F L (p, T p) :=
    ((G_smooth (n := 1)).differentiable (by norm_num) (p,T p)).hasFDerivAt
  have hc := (hF.comp p hPair).fderiv
  have hFun : F ∘ (fun q : Phase ↦ (q,T q)) = fun _ ↦ 0 := funext hZero
  rw [hFun, fderiv_const_apply] at hc
  have hEval : L (v,A v) = 0 := by
    simpa only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using
      (congrArg (fun D : Phase →L[ℝ] ℝ ↦ D v) hc).symm
  have hSplit : (v, A v) = (v, (0 : ℝ)) + (A v) • (((0,0) : Phase),(1:ℝ)) := by
    ext <;> simp
  rw [hSplit, map_add, map_smul] at hEval
  simpa only [directional, vertical, L, F, A, smul_eq_mul] using hEval

private theorem graph_phaseU_eq {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (p : Phase) :
    phaseU p (T p) = -(fderiv ℝ T p (1,0)) * vertical p (T p) := by
  have h := graph_derivative hT hZero p (1,0)
  change phaseU p (T p) + fderiv ℝ T p (1,0) * vertical p (T p) = 0 at h
  linarith

private theorem graph_phaseV_eq {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (p : Phase) :
    phaseV p (T p) = -(fderiv ℝ T p (0,1)) * vertical p (T p) := by
  have h := graph_derivative hT hZero p (0,1)
  change phaseV p (T p) + fderiv ℝ T p (0,1) * vertical p (T p) = 0 at h
  linarith

private theorem graph_gradient_dot {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (p : Phase) :
    (vertical p (T p) -
      fderiv ℝ T p (1,0) * (phaseU p (T p) - phaseV p (T p) / 2) -
      fderiv ℝ T p (0,1) * (phaseV p (T p) - phaseU p (T p) / 2)) *
        vertical p (T p) = Q p (T p) := by
  unfold Q
  rw [graph_phaseU_eq hT hZero, graph_phaseV_eq hT hZero]
  ring

private theorem graph_jacobian_phase {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (p : Phase) (hv : 0 < vertical p (T p)) :
    √(1 + (fderiv ℝ T p (1,0) - fderiv ℝ T p (0,1) / 2)^2 +
      (3/4 : ℝ) * (fderiv ℝ T p (0,1))^2) = √(Q p (T p)) / vertical p (T p) := by
  have hQ : (1 + (fderiv ℝ T p (1,0) - fderiv ℝ T p (0,1) / 2)^2 +
      (3/4 : ℝ) * (fderiv ℝ T p (0,1))^2) * (vertical p (T p))^2 = Q p (T p) := by
    unfold Q
    rw [graph_phaseU_eq hT hZero, graph_phaseV_eq hT hZero]
    ring
  rw [(eq_div_iff (pow_ne_zero 2 hv.ne')).2 hQ,
    Real.sqrt_div (Q_pos hv).le, Real.sqrt_sq_eq_abs, abs_of_pos hv]

/-- The point on the physical zero graph above a horizontal point. -/
def physicalGraphPoint (T : Phase → ℝ) (x : Phase) : Space :=
  WithLp.toLp 2 ![x.1, x.2, T (horizontalPhase x)]

/-- Projected-area Jacobian of the graph in physical coordinates. -/
def physicalGraphJacobian (T : Phase → ℝ) (x : Phase) : ℝ :=
  let D := fderiv ℝ (T ∘ horizontalPhase) x
  √(1 + D (1,0)^2 + D (0,1)^2)

private theorem graph_gradient_norm_sq (T : Phase → ℝ) (x : Phase) :
    ‖gradient physicalG (physicalGraphPoint T x)‖^2 =
      Q (horizontalPhase x) (T (horizontalPhase x)) := by
  have hp : phase (physicalGraphPoint T x) = horizontalPhase x := by
    rw [phase_eq_horizontalPhase]
    rfl
  have hz : physicalGraphPoint T x 2 = T (horizontalPhase x) := rfl
  have h := Q_eq_physical_gradient (physicalGraphPoint T x)
  rw [hp, hz] at h
  exact h.symm

private theorem graph_gradient_norm (T : Phase → ℝ) (x : Phase) :
    ‖gradient physicalG (physicalGraphPoint T x)‖ =
      √(Q (horizontalPhase x) (T (horizontalPhase x))) := by
  rw [← graph_gradient_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem physicalGraphJacobian_eq {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (x : Phase)
    (hv : 0 < vertical (horizontalPhase x) (T (horizontalPhase x))) :
    physicalGraphJacobian T x =
      ‖gradient physicalG (physicalGraphPoint T x)‖ /
        vertical (horizontalPhase x) (T (horizontalPhase x)) := by
  let a : Phase →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b : Phase →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A := a.prod ((-(1/2 : ℝ)) • a + (√(3 : ℝ)/2) • b)
  have hA : horizontalPhase = A := by
    funext y
    ext <;> simp [horizontalPhase, A, a, b]; ring
  have hDeriv :
      fderiv ℝ (T ∘ horizontalPhase) x = fderiv ℝ T (horizontalPhase x) ∘L A := by
    rw [hA]
    exact (((hT.differentiable (by norm_num) (A x)).hasFDerivAt).comp x A.hasFDerivAt).fderiv
  have hU : A (1,0) = ((1,0) : Phase) - (1/2 : ℝ) • ((0,1) : Phase) := by
    ext <;> norm_num [A,a,b]
  have hV : A (0,1) = (√(3 : ℝ)/2) • ((0,1) : Phase) := by
    ext <;> norm_num [A,a,b]
  rw [physicalGraphJacobian, hDeriv, graph_gradient_norm]
  simp only [ContinuousLinearMap.comp_apply, hU, hV, map_sub, map_smul, smul_eq_mul]
  rw [← graph_jacobian_phase hT hZero _ hv]
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  ring


private theorem graphJacobian_mul_gradient_norm {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (x : Phase)
    (hv : 0 < vertical (horizontalPhase x) (T (horizontalPhase x))) :
    physicalGraphJacobian T x * ‖gradient physicalG (physicalGraphPoint T x)‖ =
      Q (horizontalPhase x) (T (horizontalPhase x)) /
        vertical (horizontalPhase x) (T (horizontalPhase x)) := by
  rw [physicalGraphJacobian_eq hT hZero x hv, div_mul_eq_mul_div, ← sq,
    graph_gradient_norm_sq]

/-- The signed entropy per unit physical projected period area, using the
surface Jacobian and the norm of the physical Euclidean gradient. -/
def physicalSignedEntropy (T : Phase → ℝ) : ℝ :=
  physicalPeriodAverage fun x ↦
    let q := ‖gradient physicalG (physicalGraphPoint T x)‖
    physicalGraphJacobian T x * q * Real.log q

/-- The same signed entropy density after changing to phase coordinates. -/
def phaseEntropyDensity (T : Phase → ℝ) (p : Phase) : ℝ :=
  Q p (T p) / vertical p (T p) * Real.log (√(Q p (T p)))

private theorem continuous_graph_Q {T : Phase → ℝ} (hT : Continuous T) :
    Continuous (fun p ↦ Q p (T p)) := by
  have h : Continuous (fun p ↦ (p,T p)) := continuous_id.prodMk hT
  have hu := (partial_smooth (((1,0),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hv := (partial_smooth (((0,1),0) : Phase × ℝ) (n := 1)).continuous.comp h
  have hz := (partial_smooth (((0,0),1) : Phase × ℝ) (n := 1)).continuous.comp h
  unfold Q phaseU phaseV vertical
  fun_prop

private theorem continuous_graph_flux_density {T : Phase → ℝ} (hT : Continuous T)
    (hpos : ∀ p, 0 < vertical p (T p)) :
    Continuous (fun p ↦ Q p (T p) / vertical p (T p)) := by
  have hPair : Continuous (fun p ↦ (p,T p)) := continuous_id.prodMk hT
  have hv : Continuous (fun p ↦ vertical p (T p)) :=
    (partial_smooth (((0,0),1) : Phase × ℝ) (n := 1)).continuous.comp hPair
  exact (continuous_graph_Q hT).div hv (fun p ↦ (hpos p).ne')

private theorem continuous_phaseEntropyDensity {T : Phase → ℝ} (hT : Continuous T)
    (hpos : ∀ p, 0 < vertical p (T p)) : Continuous (phaseEntropyDensity T) := by
  unfold phaseEntropyDensity
  exact (continuous_graph_flux_density hT hpos).mul
    ((continuous_sqrt.comp (continuous_graph_Q hT)).log
      (fun p ↦ (sqrt_pos.2 (Q_pos (hpos p))).ne'))

theorem physicalSignedEntropy_eq_phaseAverage {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (hpos : ∀ p, 0 < vertical p (T p)) :
    physicalSignedEntropy T = phaseAverage (phaseEntropyDensity T) := by
  have hF : (fun x ↦
      let q := ‖gradient physicalG (physicalGraphPoint T x)‖
      physicalGraphJacobian T x * q * Real.log q) =
      (fun x ↦ phaseEntropyDensity T (horizontalPhase x)) := by
    funext x
    dsimp only [phaseEntropyDensity]
    rw [graphJacobian_mul_gradient_norm hT hZero x (hpos _), graph_gradient_norm]
  rw [physicalSignedEntropy, hF]
  exact physicalPeriodAverage_comp_horizontalPhase _ (continuous_phaseEntropyDensity hT.continuous hpos)

private theorem periodMean_eq_uncompensated {T : Phase → ℝ} (hT : Continuous T)
    (hpos : ∀ p, 0 < vertical p (T p))
    (hQ : phaseAverage (fun p ↦ Q p (T p)) = 1) :
    periodMean T = phaseAverage (phaseEntropyDensity T) := by
  have hH : H T = fun p ↦ phaseEntropyDensity T p + (1/2 : ℝ) * (1 - Q p (T p)) := by
    funext p
    dsimp only [phaseEntropyDensity, H]
    rw [Real.log_sqrt (Q_pos (hpos p)).le]
    ring
  change phaseAverage (H T) = phaseAverage (phaseEntropyDensity T)
  let d : Phase → ℝ := fun p ↦ 1 - Q p (T p)
  have hd : Continuous d := continuous_const.sub (continuous_graph_Q hT)
  have hScaled : Continuous (fun p ↦ (1/2 : ℝ) * d p) := continuous_const.mul hd
  have hAvg : phaseAverage d = 0 := by
    change phaseAverage (fun p ↦ 1 - Q p (T p)) = 0
    rw [phaseAverage_sub (f := fun _ ↦ 1) continuous_const (continuous_graph_Q hT),
      phaseAverage_const, hQ, sub_self]
  rw [hH]
  change phaseAverage (fun p ↦ phaseEntropyDensity T p + (1/2 : ℝ) * d p) = _
  rw [phaseAverage_add (continuous_phaseEntropyDensity hT hpos) hScaled,
    phaseAverage_const_mul, hAvg, mul_zero, add_zero]


private def graphFlux (T : Phase → ℝ) (U V Z : Phase × ℝ → ℝ) (p : Phase) : ℝ :=
  Z (p,T p) - fderiv ℝ T p (1,0) * U (p,T p) - fderiv ℝ T p (0,1) * V (p,T p)

private theorem phaseAverage_graphFlux_eq {T : Phase → ℝ} {U V Z : Phase × ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p)
    (hUShift : ∀ (p : Phase) (z : ℝ) (i j : ℤ),
      U ((p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)),z) = U (p,z))
    (hVShift : ∀ (p : Phase) (z : ℝ) (i j : ℤ),
      V ((p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)),z) = V (p,z))
    (hDiv : ∀ w, phaseDivergence U V Z w = 0) (M : ℝ) :
    phaseAverage (fun p ↦ Z (p,M)) = phaseAverage (graphFlux T U V Z) := by
  have ht₁ (v : ℝ) : T (2*π,v) = T (0,v) := by simpa using hPeriod (0,v) 1 0
  have ht₂ (u : ℝ) : T (u,2*π) = T (u,0) := by simpa using hPeriod (u,0) 0 1
  have hu₁ (v z : ℝ) : U ((2*π,v),z) = U ((0,v),z) := by
    simpa using hUShift (0,v) z 1 0
  have hv₂ (u z : ℝ) : V ((u,2*π),z) = V ((u,0),z) := by
    simpa using hVShift (u,0) z 0 1
  have hMove := movingGraphFlux_eq (2*π) M two_pi_pos.le hT hU hV hZ
    ht₁ ht₂ hu₁ hv₂ (fun p z _ _ ↦ hDiv (p,z))
  have hTop : Continuous (fun p ↦ Z (p,M)) := hZ.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hBot : Continuous (graphFlux T U V Z) := by
    have hPair : Continuous (fun p ↦ (p,T p)) := continuous_id.prodMk hT.continuous
    have cU := hU.continuous.comp hPair
    have cV := hV.continuous.comp hPair
    have cZ := hZ.continuous.comp hPair
    have cD := hT.continuous_fderiv one_ne_zero
    unfold graphFlux
    fun_prop
  have hSquare : Icc ((0,0) : Phase) (2*π,2*π) = phasePeriodSquare := by
    rw [phasePeriodSquare, Icc_prod_eq]
  rw [hSquare, phasePeriodSquare_integral _ hTop,
    show (fun p ↦ Z (p,T p) - fderiv ℝ T p (1,0) * U (p,T p) -
      fderiv ℝ T p (0,1) * V (p,T p)) = graphFlux T U V Z from rfl,
    phasePeriodSquare_integral _ hBot] at hMove
  exact congrArg (fun r : ℝ ↦ r / (2*π)^2) hMove

/-- The upward gradient flux per unit projected period area is one. -/
theorem phaseAverage_Q_div_vertical {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0)
    (hpos : ∀ p, 0 < vertical p (T p))
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p) :
    phaseAverage (fun p ↦ Q p (T p) / vertical p (T p)) = 1 := by
  have h := phaseAverage_graphFlux_eq hT gradientFluxU_smooth gradientFluxV_smooth
    gradientFluxZ_smooth hPeriod gradientFluxU_translate gradientFluxV_translate
    gradientFlux_divergence 0
  have hGraph : graphFlux T gradientFluxU gradientFluxV gradientFluxZ =
      fun p ↦ Q p (T p) / vertical p (T p) := by
    funext p
    apply (eq_div_iff (hpos p).ne').2
    exact graph_gradient_dot hT hZero p
  rw [← hGraph, ← h]
  exact phaseAverage_vertical 0

/-- The normal component of the Rellich flux gives mean squared gradient one. -/
theorem phaseAverage_Q_on_zero_graph {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0)
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p) :
    phaseAverage (fun p ↦ Q p (T p)) = 1 := by
  have hGraph : graphFlux T rellichFluxU rellichFluxV rellichFluxZ =
      fun p ↦ -Q p (T p) := by
    funext p
    have hGrad := graph_gradient_dot hT hZero p
    unfold graphFlux rellichFluxU rellichFluxV rellichFluxZ gradientFluxU gradientFluxV
    dsimp only
    linear_combination -2 * hGrad
  have hTop (M : ℝ) :
      phaseAverage (fun p ↦ Q p M - 2 * (vertical p M)^2) =
        phaseAverage (fun p ↦ -Q p (T p)) := by
    have h := phaseAverage_graphFlux_eq hT rellichFluxU_smooth rellichFluxV_smooth
      rellichFluxZ_smooth hPeriod rellichFluxU_translate rellichFluxV_translate
      rellichFlux_divergence M
    rw [hGraph] at h
    exact h
  have hConst : (fun M : ℝ ↦ phaseAverage (fun p ↦ Q p M - 2 * (vertical p M)^2)) =
      fun _ ↦ phaseAverage (fun p ↦ -Q p (T p)) := funext hTop
  have hLim := tendsto_phaseAverage_topFlux
  rw [hConst] at hLim
  have hNeg := tendsto_nhds_unique
    (tendsto_const_nhds (f := atTop) (x := phaseAverage (fun p ↦ -Q p (T p)))) hLim
  have hNegScale : phaseAverage (fun p ↦ -Q p (T p)) =
      -1 * phaseAverage (fun p ↦ Q p (T p)) := by
    simpa only [neg_mul, one_mul] using phaseAverage_const_mul (-1) (fun p ↦ Q p (T p))
  rw [hNegScale] at hNeg
  linarith


/-- The upward gradient flux has average one over the physical projected cell. -/
theorem physicalPeriodAverage_graphJacobian_mul_gradient {T : Phase → ℝ}
    (hT : ContDiff ℝ 1 T) (hZero : ∀ p, G p (T p) = 0)
    (hpos : ∀ p, 0 < vertical p (T p))
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p) :
    physicalPeriodAverage (fun x ↦
      physicalGraphJacobian T x * ‖gradient physicalG (physicalGraphPoint T x)‖) = 1 := by
  let F : Phase → ℝ := fun p ↦ Q p (T p) / vertical p (T p)
  have hF : (fun x ↦ physicalGraphJacobian T x * ‖gradient physicalG (physicalGraphPoint T x)‖) =
      fun x ↦ F (horizontalPhase x) :=
    funext fun x ↦ graphJacobian_mul_gradient_norm hT hZero x (hpos _)
  rw [hF]
  exact (physicalPeriodAverage_comp_horizontalPhase F
    (continuous_graph_flux_density hT.continuous hpos)).trans
    (phaseAverage_Q_div_vertical hT hZero hpos hPeriod)

/-- The squared Euclidean gradient has average one over the physical projected cell. -/
theorem physicalPeriodAverage_graph_gradient_sq {T : Phase → ℝ}
    (hT : ContDiff ℝ 1 T) (hZero : ∀ p, G p (T p) = 0)
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p) :
    physicalPeriodAverage (fun x ↦ ‖gradient physicalG (physicalGraphPoint T x)‖^2) = 1 := by
  simp_rw [graph_gradient_norm_sq]
  exact (physicalPeriodAverage_comp_horizontalPhase (fun p ↦ Q p (T p))
    (continuous_graph_Q hT.continuous)).trans (phaseAverage_Q_on_zero_graph hT hZero hPeriod)

/-- The compensated numerical integrand has exactly the physical signed
entropy average on a smooth, periodic zero graph with positive vertical derivative. -/
theorem periodMean_eq_physicalSignedEntropy {T : Phase → ℝ} (hT : ContDiff ℝ 1 T)
    (hZero : ∀ p, G p (T p) = 0) (hpos : ∀ p, 0 < vertical p (T p))
    (hPeriod : ∀ (p : Phase) (i j : ℤ),
      T (p.1 + (i : ℝ)*(2*π), p.2 + (j : ℝ)*(2*π)) = T p) :
    periodMean T = physicalSignedEntropy T :=
  (periodMean_eq_uncompensated hT.continuous hpos
    (phaseAverage_Q_on_zero_graph hT hZero hPeriod)).trans
    (physicalSignedEntropy_eq_phaseAverage hT hZero hpos).symm

end

end ABG4.Periodic
