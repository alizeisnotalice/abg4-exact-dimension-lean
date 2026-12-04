module

public import ABG4.MovingGraphIntegral

@[expose] public section

namespace ABG4.Periodic

open MeasureTheory Set
open scoped ContDiff

private theorem cappedGraphSection_contDiff (M : ℝ) {T : Phase → ℝ} {F : Phase × ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun p => ∫ z in T p..M, F (p, z)) := by
  let G : Phase × ℝ → ℝ := fun w =>
    (M - T w.1) * F (w.1, (M - T w.1) * w.2 + T w.1)
  have hG : ContDiff ℝ 1 G := by
    unfold G
    fun_prop
  have hEq (p : Phase) : (∫ s in (0 : ℝ)..1, G (p, s)) = ∫ z in T p..M, F (p, z) := by
    simp only [G, intervalIntegral.integral_const_mul]
    simpa only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (fun z => F (p, z)) (M - T p) (T p))
  simpa [hEq] using hG.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

/-- The oriented divergence integral between a graph and a flat cap equals the
top flux minus the upward graph flux when the normal component vanishes on the
four vertical sides. -/
theorem cappedGraphDivergence_integral_eq_flux (L M : ℝ) {T : Phase → ℝ}
    {U V Z : Phase × ℝ → ℝ} (hL : 0 ≤ L) (hT : ContDiff ℝ 1 T)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hU₁ : ∀ v z, U ((L, v), z) = 0 ∧ U ((0, v), z) = 0)
    (hV₂ : ∀ u z, V ((u, L), z) = 0 ∧ V ((u, 0), z) = 0) :
    (∫ p in Icc ((0, 0) : Phase) (L, L), ∫ z in T p..M,
      fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1)) =
      (∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, M)) -
        ∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, T p) -
          fderiv ℝ T p (1, 0) * U (p, T p) - fderiv ℝ T p (0, 1) * V (p, T p) := by
  let K : Set Phase := Icc (0, 0) (L, L)
  let Ubar : Phase → ℝ := fun p => ∫ z in T p..M, U (p, z)
  let Vbar : Phase → ℝ := fun p => ∫ z in T p..M, V (p, z)
  let D : Phase → ℝ := fun p => fderiv ℝ Ubar p (1, 0) + fderiv ℝ Vbar p (0, 1)
  have hK : IsCompact K := isCompact_Icc
  have hUbar : ContDiff ℝ 1 Ubar := cappedGraphSection_contDiff M hT hU
  have hVbar : ContDiff ℝ 1 Vbar := cappedGraphSection_contDiff M hT hV
  have hUx (v : ℝ) : Ubar (L, v) = 0 ∧ Ubar (0, v) = 0 := by
    constructor
    · simp [Ubar, fun z => (hU₁ v z).1]
    · simp [Ubar, fun z => (hU₁ v z).2]
  have hVy (u : ℝ) : Vbar (u, L) = 0 ∧ Vbar (u, 0) = 0 := by
    constructor
    · simp [Vbar, fun z => (hV₂ u z).1]
    · simp [Vbar, fun z => (hV₂ u z).2]
  have hD : Continuous D := by
    have hUbar' := hUbar.continuous_fderiv one_ne_zero
    have hVbar' := hVbar.continuous_fderiv one_ne_zero
    unfold D
    fun_prop
  have hDi := hD.continuousOn.integrableOn_compact (μ := volume) hK
  have hZero : (∫ p in K, D p) = 0 := by
    have hrect := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Ubar Vbar
      (fderiv ℝ Ubar) (fderiv ℝ Vbar) (0, 0) (L, L) ⟨hL, hL⟩
      hUbar.continuous.continuousOn hVbar.continuous.continuousOn
      (fun p _ => (hUbar.differentiable one_ne_zero p).hasFDerivAt)
      (fun p _ => (hVbar.differentiable one_ne_zero p).hasFDerivAt) hDi
    simpa only [(hUx _).1, (hUx _).2, (hVy _).1, (hVy _).2,
      intervalIntegral.integral_zero, sub_self, zero_add] using hrect
  let B : Phase → ℝ := fun p =>
    Z (p, T p) - fderiv ℝ T p (1, 0) * U (p, T p) -
      fderiv ℝ T p (0, 1) * V (p, T p)
  have hSect (p : Phase) :
      (∫ z in T p..M, fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1)) = D p + (Z (p, M) - B p) := by
    have hInt {F : Phase × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (e : Phase × ℝ) :
        IntervalIntegrable (fun z => fderiv ℝ F (p, z) e) volume (T p) M := by
      have hFd := hF.continuous_fderiv one_ne_zero
      apply Continuous.intervalIntegrable
      fun_prop
    have hZd (z : ℝ) : HasDerivAt (fun t => Z (p, t))
        (fderiv ℝ Z (p, z) ((0, 0), 1)) z := by
      have ht : HasDerivAt (fun t : ℝ => (p, t)) (((0, 0), 1) : Phase × ℝ) z :=
        (hasDerivAt_const z p).prodMk (hasDerivAt_id z)
      exact (hZ.differentiable one_ne_zero (p, z)).hasFDerivAt.comp_hasDerivAt z ht
    have hZi := hInt hZ ((0, 0), 1)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hZd z) hZi
    have hUi := hInt hU ((1, 0), 0)
    have hVi := hInt hV ((0, 1), 0)
    rw [intervalIntegral.integral_add (hUi.add hVi) hZi,
      intervalIntegral.integral_add hUi hVi, hFTC]
    have hUF := movingGraphIntegral_fderiv M hT hU p (1, 0)
    have hVF := movingGraphIntegral_fderiv M hT hV p (0, 1)
    change fderiv ℝ Ubar p (1, 0) = _ at hUF
    change fderiv ℝ Vbar p (0, 1) = _ at hVF
    unfold D B
    linarith
  have hTop : Continuous (fun p : Phase => Z (p, M)) := hZ.continuous.comp
    (continuous_id.prodMk continuous_const)
  have hBottom : Continuous B := by
    have hTc := hT.continuous
    have hTd := hT.continuous_fderiv one_ne_zero
    have hUc := hU.continuous
    have hVc := hV.continuous
    have hZc := hZ.continuous
    unfold B
    fun_prop
  have hTopi := hTop.continuousOn.integrableOn_compact (μ := volume) hK
  have hBottomi := hBottom.continuousOn.integrableOn_compact (μ := volume) hK
  have hSubi : IntegrableOn (fun p => Z (p, M) - B p) K := hTopi.sub hBottomi
  change (∫ p in K, ∫ z in T p..M, _) = (∫ p in K, Z (p, M)) - ∫ p in K, B p
  simp_rw [hSect]
  rw [integral_add hDi hSubi, hZero, zero_add, integral_sub hTopi hBottomi]

end ABG4.Periodic
