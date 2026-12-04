module

public import ABG4.PeriodicGenerator
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

namespace ABG4.Periodic

open MeasureTheory Set
open scoped ContDiff Topology

private def graphPoint (M : ℝ) (T : Phase → ℝ) (p : Phase) (s : ℝ) : Phase × ℝ :=
  (p, (1 - s) * T p + s * M)

private theorem integral_graphPoint_eq (M : ℝ) (T : Phase → ℝ)
    (F : Phase × ℝ → ℝ) (p : Phase) :
    (∫ s in (0 : ℝ)..1, (M - T p) * F (graphPoint M T p s)) = ∫ z in T p..M, F (p, z) := by
  have harg (s : ℝ) : (1 - s) * T p + s * M = (M - T p) * s + T p := by ring
  simp only [graphPoint, harg, intervalIntegral.integral_const_mul]
  simpa only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (fun z => F (p, z)) (M - T p) (T p))

private def graphHorizontal (M : ℝ) (T : Phase → ℝ) (F : Phase × ℝ → ℝ)
    (p : Phase) (s : ℝ) : ℝ :=
  (M - T p) * F (graphPoint M T p s)

private theorem graphHorizontal_contDiff (M s : ℝ) {T : Phase → ℝ} {F : Phase × ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun p => graphHorizontal M T F p s) := by
  unfold graphHorizontal graphPoint
  fun_prop

private noncomputable def graphHorizontalPartial (M : ℝ) (T : Phase → ℝ)
    (F : Phase × ℝ → ℝ) (p e : Phase) (s : ℝ) : ℝ :=
  (M - T p) * fderiv ℝ F (graphPoint M T p s) (e, 0) +
    (M - T p) * ((1 - s) * fderiv ℝ T p e) *
      fderiv ℝ F (graphPoint M T p s) ((0, 0), 1) -
    fderiv ℝ T p e * F (graphPoint M T p s)

private theorem graphHorizontal_deriv (M s : ℝ) {T : Phase → ℝ} {F : Phase × ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hF : ContDiff ℝ 1 F) (p e : Phase) :
    fderiv ℝ (fun q => graphHorizontal M T F q s) p e =
      graphHorizontalPartial M T F p e s := by
  unfold graphHorizontalPartial
  have hTd := (hT.differentiable one_ne_zero p).hasFDerivAt
  have hpt : HasFDerivAt (fun q => graphPoint M T q s)
      ((ContinuousLinearMap.id ℝ Phase).prod ((1 - s) • fderiv ℝ T p)) p := by
    exact (hasFDerivAt_id p).prodMk ((hTd.const_mul (1 - s)).add_const (s * M))
  have hd := (hTd.const_sub M).mul
    ((hF.differentiable one_ne_zero (graphPoint M T p s)).hasFDerivAt.comp p hpt)
  change HasFDerivAt (fun q => graphHorizontal M T F q s) _ p at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, neg_apply,
    Function.comp_apply]
  have he : (e, (1 - s) * fderiv ℝ T p e) =
      (e, 0) + ((1 - s) * fderiv ℝ T p e) • (((0, 0), 1) : Phase × ℝ) := by simp
  rw [he, map_add, map_smul]
  simp only [smul_eq_mul]
  ring

private theorem graphPoint_vertical_deriv (M : ℝ) (T : Phase → ℝ)
    {F : Phase × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (p : Phase) (s : ℝ) :
    HasDerivAt (fun t => F (graphPoint M T p t))
      ((M - T p) * fderiv ℝ F (graphPoint M T p s) ((0, 0), 1)) s := by
  have ht : HasDerivAt (fun t => (1 - t) * T p + t * M) (M - T p) s := by
    convert (((hasDerivAt_id s).const_sub 1).mul_const (T p)).add
      ((hasDerivAt_id s).mul_const M) using 1
    · funext t
      simp only [id_eq, Pi.add_apply]
    · ring
  have hpt : HasDerivAt (fun t => graphPoint M T p t) ((0, 0), M - T p) s :=
    (hasDerivAt_const s p).prodMk ht
  have hv := (hF.differentiable one_ne_zero (graphPoint M T p s)).hasFDerivAt.comp_hasDerivAt s hpt
  change HasDerivAt (fun t => F (graphPoint M T p t))
    (fderiv ℝ F (graphPoint M T p s) ((0, 0), M - T p)) s at hv
  rw [show (((0, 0), M - T p) : Phase × ℝ) =
    (M - T p) • (((0, 0), 1) : Phase × ℝ) by simp, map_smul, smul_eq_mul] at hv
  exact hv

private noncomputable def graphVertical (M : ℝ) (T : Phase → ℝ)
    (U V Z : Phase × ℝ → ℝ) (p : Phase) (s : ℝ) : ℝ :=
  Z (graphPoint M T p s) - (1 - s) *
    (fderiv ℝ T p (1, 0) * U (graphPoint M T p s) +
      fderiv ℝ T p (0, 1) * V (graphPoint M T p s))

private theorem graphVertical_deriv (M : ℝ) {T : Phase → ℝ} {U V Z : Phase × ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (p : Phase) (s : ℝ) :
    HasDerivAt (graphVertical M T U V Z p)
      ((M - T p) * (fderiv ℝ U (graphPoint M T p s) ((1, 0), 0) +
        fderiv ℝ V (graphPoint M T p s) ((0, 1), 0) +
        fderiv ℝ Z (graphPoint M T p s) ((0, 0), 1)) -
        (graphHorizontalPartial M T U p (1, 0) s +
          graphHorizontalPartial M T V p (0, 1) s)) s := by
  have hd := (graphPoint_vertical_deriv M T hZ p s).sub
    (((hasDerivAt_id s).const_sub 1).mul
      (((graphPoint_vertical_deriv M T hU p s).const_mul (fderiv ℝ T p (1, 0))).add
        ((graphPoint_vertical_deriv M T hV p s).const_mul (fderiv ℝ T p (0, 1)))))
  change HasDerivAt (graphVertical M T U V Z p) _ s at hd
  convert hd using 1
  simp only [graphHorizontalPartial, id_eq, Pi.add_apply, neg_mul, one_mul]
  ring

private theorem graphHorizontalPartial_continuous (M : ℝ) {T : Phase → ℝ}
    {F : Phase × ℝ → ℝ} (hT : ContDiff ℝ 1 T) (hF : ContDiff ℝ 1 F) (e : Phase) :
    Continuous (fun w : Phase × ℝ => graphHorizontalPartial M T F w.1 e w.2) := by
  have hTc := hT.continuous
  have hFc := hF.continuous
  have hTd := hT.continuous_fderiv one_ne_zero
  have hFd := hF.continuous_fderiv one_ne_zero
  unfold graphHorizontalPartial graphPoint
  fun_prop

/-- Leibniz's rule for a section integral with moving lower endpoint. -/
theorem movingGraphIntegral_fderiv (M : ℝ) {T : Phase → ℝ} {F : Phase × ℝ → ℝ}
    (hT : ContDiff ℝ 1 T) (hF : ContDiff ℝ 1 F) (p e : Phase) :
    fderiv ℝ (fun q => ∫ z in T q..M, F (q, z)) p e =
      (∫ z in T p..M, fderiv ℝ F (p, z) (e, 0)) - fderiv ℝ T p e * F (p, T p) := by
  let H := graphHorizontal M T F
  have hH : ContDiff ℝ 1 (Function.uncurry H) := by
    unfold H graphHorizontal graphPoint Function.uncurry
    fun_prop
  have hHs : ContDiff ℝ 1 (Function.uncurry fun (s : ℝ) (q : Phase) => H q s) :=
    hH.comp (show ContDiff ℝ 1 (fun w : ℝ × Phase => (w.2, w.1)) by fun_prop)
  have hInt (q : Phase) : (∫ s in (0 : ℝ)..1, H q s) = ∫ z in T q..M, F (q, z) :=
    integral_graphPoint_eq M T F q
  have hParam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := (0 : ℝ)) (b := 1) (x₀ := p) (u := Set.univ) Filter.univ_mem hH.contDiffOn
  have hCLM : IntervalIntegrable (fun s => fderiv ℝ (fun q => H q s) p) volume 0 1 :=
    (Continuous.fderiv hHs continuous_const le_rfl).intervalIntegrable 0 1
  rw [show (fun q => ∫ z in T q..M, F (q, z)) = (fun q => ∫ s in (0 : ℝ)..1, H q s) from
    funext (fun q => (hInt q).symm), hParam.fderiv,
    ContinuousLinearMap.intervalIntegral_apply hCLM e]
  simp_rw [show ∀ s : ℝ, fderiv ℝ (fun q => H q s) p e =
      graphHorizontalPartial M T F p e s from
    fun s => graphHorizontal_deriv M s hT hF p e]
  let W := fun s => (M - T p) * fderiv ℝ F (graphPoint M T p s) (e, 0)
  let B := fun s => (1 - s) * (fderiv ℝ T p e * F (graphPoint M T p s))
  have hSlope (s : ℝ) : HasDerivAt B (graphHorizontalPartial M T F p e s - W s) s := by
    have hd := ((hasDerivAt_id s).const_sub 1).mul
      ((graphPoint_vertical_deriv M T hF p s).const_mul (fderiv ℝ T p e))
    change HasDerivAt B _ s at hd
    convert hd using 1
    simp only [graphHorizontalPartial, W, id_eq]
    ring
  have hD : IntervalIntegrable (graphHorizontalPartial M T F p e) volume 0 1 :=
    ((graphHorizontalPartial_continuous M hT hF e).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hF' := hF.continuous_fderiv one_ne_zero
  have hWc : Continuous W := by
    unfold W graphPoint
    fun_prop
  have hWi : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hSlope s) (hD.sub hWi)
  have hAffine : (∫ s in (0 : ℝ)..1, W s) = ∫ z in T p..M, fderiv ℝ F (p, z) (e, 0) :=
    integral_graphPoint_eq M T (fun w => fderiv ℝ F w (e, 0)) p
  rw [intervalIntegral.integral_sub hD hWi, hAffine] at hFTC
  simp only [B, graphPoint, sub_self, zero_mul, sub_zero, one_mul, add_zero, zero_sub] at hFTC
  linarith

/-- The oriented integral of the divergence between the graph of `T` and height `M`
equals the top flux minus the upward graph flux. The four endpoint assumptions
cancel the opposing horizontal face integrals. -/
theorem movingGraphDivergence_integral_eq_flux (L M : ℝ) {T : Phase → ℝ}
    {U V Z : Phase × ℝ → ℝ} (hL : 0 ≤ L) (hT : ContDiff ℝ 1 T)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hT₁ : ∀ v, T (L, v) = T (0, v)) (hT₂ : ∀ u, T (u, L) = T (u, 0))
    (hU₁ : ∀ v z, U ((L, v), z) = U ((0, v), z))
    (hV₂ : ∀ u z, V ((u, L), z) = V ((u, 0), z)) :
    (∫ p in Icc ((0, 0) : Phase) (L, L), ∫ z in T p..M,
      fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1)) =
      (∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, M)) -
        ∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, T p) -
          fderiv ℝ T p (1, 0) * U (p, T p) - fderiv ℝ T p (0, 1) * V (p, T p) := by
  let K : Set Phase := Icc (0, 0) (L, L)
  let J : Set ℝ := Icc 0 1
  let D : Phase × ℝ → ℝ := fun w =>
    graphHorizontalPartial M T U w.1 (1, 0) w.2 +
      graphHorizontalPartial M T V w.1 (0, 1) w.2
  have hD : Continuous D :=
    (graphHorizontalPartial_continuous M hT hU (1, 0)).add
      (graphHorizontalPartial_continuous M hT hV (0, 1))
  have hK : IsCompact K := isCompact_Icc
  have hJ : IsCompact J := isCompact_Icc
  have hDi : IntegrableOn D (K ×ˢ J) ((volume : Measure Phase).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hD.continuousOn.integrableOn_compact (hK.prod hJ)
  have hDis : IntegrableOn (fun w : ℝ × Phase => D w.swap) (J ×ˢ K)
      ((volume : Measure ℝ).prod (volume : Measure Phase)) := by
    rw [← Measure.volume_eq_prod]
    exact (hD.comp continuous_swap).continuousOn.integrableOn_compact (hJ.prod hK)
  have hHor (s : ℝ) : (∫ p in K, D (p, s)) = 0 := by
    let F := fun p => graphHorizontal M T U p s
    let G := fun p => graphHorizontal M T V p s
    have hF : ContDiff ℝ 1 F := graphHorizontal_contDiff M s hT hU
    have hG : ContDiff ℝ 1 G := graphHorizontal_contDiff M s hT hV
    have hmatchF : ∀ v, F (L, v) = F (0, v) := by
      intro v
      simp only [F, graphHorizontal, graphPoint, hT₁, hU₁]
    have hmatchG : ∀ u, G (u, L) = G (u, 0) := by
      intro u
      simp only [G, graphHorizontal, graphPoint, hT₂, hV₂]
    have hderivF (p : Phase) : fderiv ℝ F p (1, 0) = graphHorizontalPartial M T U p (1, 0) s :=
      graphHorizontal_deriv M s hT hU p (1, 0)
    have hderivG (p : Phase) : fderiv ℝ G p (0, 1) = graphHorizontalPartial M T V p (0, 1) s :=
      graphHorizontal_deriv M s hT hV p (0, 1)
    have hInt : IntegrableOn (fun p => fderiv ℝ F p (1, 0) + fderiv ℝ G p (0, 1)) K := by
      simp_rw [hderivF, hderivG]
      exact (hD.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
    have hrect := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G
      (fderiv ℝ F) (fderiv ℝ G) (0, 0) (L, L) ⟨hL, hL⟩
      hF.continuous.continuousOn hG.continuous.continuousOn
      (fun p _ => (hF.differentiable one_ne_zero p).hasFDerivAt)
      (fun p _ => (hG.differentiable one_ne_zero p).hasFDerivAt) hInt
    simp only [hderivF, hderivG, hmatchF, hmatchG, sub_self, zero_add] at hrect
    exact hrect
  have hZero : (∫ p in K, ∫ s in J, D (p, s)) = 0 := by
    calc
      (∫ p in K, ∫ s in J, D (p, s)) =
          ∫ w in K ×ˢ J, D w ∂(volume.prod volume) := (setIntegral_prod D hDi).symm
      _ = ∫ w in J ×ˢ K, D w.swap ∂(volume.prod volume) := (setIntegral_prod_swap K J D).symm
      _ = ∫ s in J, ∫ p in K, D (p, s) := setIntegral_prod _ hDis
      _ = 0 := by simp only [hHor, integral_zero]
  let divF : Phase × ℝ → ℝ := fun w =>
    fderiv ℝ U w ((1, 0), 0) + fderiv ℝ V w ((0, 1), 0) + fderiv ℝ Z w ((0, 0), 1)
  let W : Phase × ℝ → ℝ := fun w =>
    (M - T w.1) * divF (graphPoint M T w.1 w.2)
  have hTc := hT.continuous
  have hUc := hU.continuous
  have hVc := hV.continuous
  have hZc := hZ.continuous
  have hTd := hT.continuous_fderiv one_ne_zero
  have hUd := hU.continuous_fderiv one_ne_zero
  have hVd := hV.continuous_fderiv one_ne_zero
  have hZd := hZ.continuous_fderiv one_ne_zero
  have hW : Continuous W := by
    unfold W divF graphPoint
    fun_prop
  have hVert (p : Phase) : (∫ z in T p..M, divF (p, z)) =
      (∫ s in J, D (p, s)) + (graphVertical M T U V Z p 1 - graphVertical M T U V Z p 0) := by
    have hDeriv (s : ℝ) : HasDerivAt (graphVertical M T U V Z p) (W (p, s) - D (p, s)) s :=
      graphVertical_deriv M hU hV hZ p s
    have hWi : IntervalIntegrable (fun s => W (p, s)) volume 0 1 :=
      (hW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    have hDsi : IntervalIntegrable (fun s => D (p, s)) volume 0 1 :=
      (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
      (hWi.sub hDsi)
    rw [intervalIntegral.integral_sub hWi hDsi] at hFTC
    have hAffine : (∫ s in (0 : ℝ)..1, W (p, s)) = ∫ z in T p..M, divF (p, z) :=
      integral_graphPoint_eq M T divF p
    rw [hAffine, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))] at hFTC
    linarith
  have hCont (s : ℝ) : Continuous (fun p => graphVertical M T U V Z p s) := by
    unfold graphVertical graphPoint
    fun_prop
  have hInt (s : ℝ) : IntegrableOn (fun p => graphVertical M T U V Z p s) K :=
    (hCont s).continuousOn.integrableOn_compact hK
  have hInner : IntegrableOn (fun p => ∫ s in J, D (p, s)) K := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hDi
    exact hDi.integral_prod_left
  change (∫ p in K, ∫ z in T p..M, divF (p, z)) = _
  simp_rw [hVert]
  have hDiff : IntegrableOn (fun p => graphVertical M T U V Z p 1 - graphVertical M T U V Z p 0)
      K := (hInt 1).sub (hInt 0)
  rw [integral_add hInner hDiff, hZero, zero_add, integral_sub (hInt 1) (hInt 0)]
  have hTop (p : Phase) : graphVertical M T U V Z p 1 = Z (p, M) := by
    simp [graphVertical, graphPoint]
  have hBottom (p : Phase) : graphVertical M T U V Z p 0 =
      Z (p, T p) - fderiv ℝ T p (1, 0) * U (p, T p) -
        fderiv ℝ T p (0, 1) * V (p, T p) := by
    simp only [graphVertical, graphPoint, sub_zero, one_mul, zero_mul, add_zero]
    ring
  simp_rw [hTop, hBottom, K]

/-- For a divergence-free field the top and upward graph fluxes agree. -/
theorem movingGraphFlux_eq (L M : ℝ) {T : Phase → ℝ} {U V Z : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hT : ContDiff ℝ 1 T)
    (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hT₁ : ∀ v, T (L, v) = T (0, v)) (hT₂ : ∀ u, T (u, L) = T (u, 0))
    (hU₁ : ∀ v z, U ((L, v), z) = U ((0, v), z))
    (hV₂ : ∀ u z, V ((u, L), z) = V ((u, 0), z))
    (hdiv : ∀ p z, p ∈ Icc ((0, 0) : Phase) (L, L) → z ∈ uIcc (T p) M →
      fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1) = 0) :
    (∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, M)) =
      ∫ p in Icc ((0, 0) : Phase) (L, L), Z (p, T p) -
        fderiv ℝ T p (1, 0) * U (p, T p) - fderiv ℝ T p (0, 1) * V (p, T p) := by
  have h := movingGraphDivergence_integral_eq_flux L M hL hT hU hV hZ hT₁ hT₂ hU₁ hV₂
  have hZero : (∫ p in Icc ((0, 0) : Phase) (L, L), ∫ z in T p..M,
      fderiv ℝ U (p, z) ((1, 0), 0) + fderiv ℝ V (p, z) ((0, 1), 0) +
        fderiv ℝ Z (p, z) ((0, 0), 1)) = 0 := by
    calc
      _ = ∫ _ : Phase in Icc ((0, 0) : Phase) (L, L), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro p hp
        calc
          _ = ∫ _ : ℝ in T p..M, (0 : ℝ) :=
            intervalIntegral.integral_congr (fun z hz => hdiv p z hp hz)
          _ = 0 := by simp
      _ = 0 := by simp
  rw [hZero] at h
  exact sub_eq_zero.mp h.symm

end ABG4.Periodic
