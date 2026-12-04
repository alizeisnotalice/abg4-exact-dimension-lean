module

public import ABG4.RellichDivergence
public import ABG4.RellichBoundaryAlgebra
public import ABG4.RellichBulk
public import ABG4.CappedGraphIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Rellich estimate on a smooth graph cap

The field has vertical multiplier `ψ e₃`. The bottom contribution is
computed against projected Lebesgue measure, with the actual graph Jacobian
in the squared-gradient trace. The support of the multiplier localizes
the required interior energy.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Interval Topology

noncomputable section

/-- Horizontal square used to localize the smooth cap after translation. -/
def rellichSquare (L : ℝ) : Set Phase := Icc ((0,0) : Phase) (L,L)

/-- Region below the flat top and above the graph, with its sides included. -/
def rellichGraphCap (P : Phase → ℝ) (L M : ℝ) : Set (Phase × ℝ) :=
  {w | w.1 ∈ rellichSquare L ∧ P w.1 ≤ w.2 ∧ w.2 ≤ M}

theorem isCompact_rellichGraphCap {P : Phase → ℝ} (hP : Continuous P) (L M : ℝ) :
    IsCompact (rellichGraphCap P L M) := by
  have hK : IsCompact (rellichSquare L) := isCompact_Icc
  obtain ⟨a, ha⟩ := (hK.image hP).bddBelow
  have hC : IsCompact (rellichSquare L ×ˢ Icc a M) := hK.prod isCompact_Icc
  have hS : IsClosed (rellichGraphCap P L M) :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hP.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact hC.of_isClosed_subset hS (fun w hw ↦
    ⟨hw.1, (ha ⟨w.1, hw.1, rfl⟩).trans hw.2.1, hw.2.2⟩)

theorem integral_rellichGraphCap_eq_iterated {P : Phase → ℝ} (hP : Continuous P) (L M : ℝ)
    (hTop : ∀ p ∈ rellichSquare L, P p ≤ M) {F : Phase × ℝ → ℝ} (hF : Continuous F) :
    (∫ w in rellichGraphCap P L M, F w) =
      ∫ p in rellichSquare L, ∫ z in P p..M, F (p,z) := by
  let S := rellichGraphCap P L M
  let K := rellichSquare L
  have hS := isCompact_rellichGraphCap hP L M
  have hK : MeasurableSet K := measurableSet_Icc
  have hi : Integrable (S.indicator F) ((volume : Measure Phase).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hS.measurableSet]
    exact hF.continuousOn.integrableOn_compact hS
  change (∫ w in S, F w) = ∫ p in K, ∫ z in P p..M, F (p,z)
  rw [← integral_indicator hS.measurableSet, Measure.volume_eq_prod, integral_prod _ hi,
    ← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp, intervalIntegral.integral_of_le (hTop p hp),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with z
    have hz : (p,z) ∈ S ↔ z ∈ Icc (P p) M := by
      change (p ∈ K ∧ P p ≤ z ∧ z ≤ M) ↔ _
      simp [hp]
    by_cases h : z ∈ Icc (P p) M
    · rw [indicator_of_mem (hz.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hm ↦ h (hz.mp hm)), indicator_of_notMem h]
  · rw [indicator_of_notMem hp]
    have hZero : (fun z : ℝ ↦ S.indicator F (p,z)) = fun _ ↦ 0 := by
      funext z
      exact indicator_of_notMem (s := S) (a := (p,z))
        (fun hw ↦ hp (show p ∈ K from hw.1)) F
    rw [hZero, integral_zero]

/-- Trace of the correction on its lower graph. -/
def rellichGraphTrace (P : Phase → ℝ) (v : Phase × ℝ → ℝ) (p : Phase) : ℝ :=
  v (p,P p)

/-- Squared horizontal slope of the lower graph. -/
def rellichSlopeSq (P : Phase → ℝ) (p : Phase) : ℝ :=
  (fderiv ℝ P p (1,0))^2 + (fderiv ℝ P p (0,1))^2

/-- Euclidean graph area density relative to the horizontal projection. -/
def rellichGraphJacobian (P : Phase → ℝ) (p : Phase) : ℝ :=
  Real.sqrt (1 + rellichSlopeSq P p)

/-- Squared horizontal gradient of the trace, in the projected variables. -/
def rellichTraceGradSq (P : Phase → ℝ) (v : Phase × ℝ → ℝ) (p : Phase) : ℝ :=
  rellichSlopeSq (rellichGraphTrace P v) p

theorem rellichGraphTrace_deriv {P : Phase → ℝ} {v : Phase × ℝ → ℝ}
    (hP : Differentiable ℝ P) (hv : Differentiable ℝ v) (p e : Phase) :
    fderiv ℝ (rellichGraphTrace P v) p e =
      fderiv ℝ v (p,P p) (e,0) + fderiv ℝ P p e * cartPartial v 2 (p,P p) := by
  let A := fderiv ℝ P p
  have hGraph : HasFDerivAt (fun q : Phase ↦ (q,P q))
      ((ContinuousLinearMap.id ℝ Phase).prod A) p :=
    (hasFDerivAt_id p).prodMk (hP p).hasFDerivAt
  have h := ((hv (p,P p)).hasFDerivAt.comp p hGraph).fderiv
  change fderiv ℝ (rellichGraphTrace P v) p = _ at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  have hSplit : (e, A e) = (e, (0 : ℝ)) + (A e) • (((0,0) : Phase),(1:ℝ)) := by
    ext <;> simp
  rw [hSplit, map_add, map_smul]
  rfl

/-- The signed bottom contribution in projected area. The exterior conormal
has Cartesian components `(∂₁P, ∂₂P, -1)`. -/
def rellichBottomFlux (P : Phase → ℝ) (v ψ : Phase × ℝ → ℝ) (p : Phase) : ℝ :=
  fderiv ℝ P p (1,0) * rellichComponent v ψ 0 (p,P p) +
    fderiv ℝ P p (0,1) * rellichComponent v ψ 1 (p,P p) -
    rellichComponent v ψ 2 (p,P p)

/-- The localized interior density for the vertical Rellich multiplier. -/
def rellichVolumeDensity (v ψ : Phase × ℝ → ℝ) : Phase × ℝ → ℝ :=
  ABG4.Rellich.rellichBulk (2 : Fin 3) (cartPartial v) (cartPartial ψ) ψ (cartLaplacian v)



/-- Splitting off the last Cartesian coordinate preserves Euclidean volume. -/
theorem measurePreserving_cartCoordinates : MeasurePreserving cartCoordinates := by
  have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have hswap : MeasurePreserving (Prod.swap : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) :=
    Measure.measurePreserving_swap
  have hprod := (volume_preserving_finTwoArrow ℝ).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  convert hprod.comp (hswap.comp hsplit) using 1
  funext x
  rw [cartCoordinates_apply]
  change ((x 0,x 1),x 2) =
    ((x ((Fin.last 2).succAbove 0),x ((Fin.last 2).succAbove 1)),x (Fin.last 2))
  rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  rfl

theorem cartPartial_eq_gradient_coordinate {v : Phase × ℝ → ℝ} (hv : Differentiable ℝ v)
    (x : Space) (i : Fin 3) :
    cartPartial v i (cartCoordinates x) = gradient (v ∘ cartCoordinates) x i := by
  rw [cartPartial_eq_physical_fderiv hv, EuclideanSpace.basisFun_apply, ← inner_gradient_left]
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]

/-- The Cartesian energy in the cap is the actual Euclidean gradient energy. -/
theorem cartGradSq_eq_norm_gradient {v : Phase × ℝ → ℝ} (hv : Differentiable ℝ v)
    (x : Space) :
    cartGradSq v (cartCoordinates x) = ‖gradient (v ∘ cartCoordinates) x‖^2 := by
  simp only [cartGradSq, EuclideanSpace.real_norm_sq_eq, cartPartial_eq_gradient_coordinate hv]


/-- The three coordinate expressions are the components of the Euclidean
Rellich field with the vertical multiplier. -/
theorem rellichComponent_eq_physical_vector {v ψ : Phase × ℝ → ℝ}
    (hv : Differentiable ℝ v) (x : Space) (i : Fin 3) :
    let g := gradient (v ∘ cartCoordinates) x
    let X : Space := ψ (cartCoordinates x) • EuclideanSpace.single (2 : Fin 3) 1
    rellichComponent v ψ i (cartCoordinates x) = (‖g‖^2 • X - (2 * ⟪X,g⟫_ℝ) • g) i := by
  dsimp only
  rw [rellichComponent, cartGradSq_eq_norm_gradient hv]
  simp only [cartPartial_eq_gradient_coordinate hv, real_inner_smul_left,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hi : i = 2 <;> simp [hi] <;> ring

private theorem rellichVolumeDensity_eq_divergence {v ψ : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ) (w : Phase × ℝ) :
    rellichVolumeDensity v ψ w = ∑ i : Fin 3, cartPartial (rellichComponent v ψ i) i w := by
  rw [rellichComponent_divergence hv hψ]
  simp only [rellichVolumeDensity, ABG4.Rellich.rellichBulk, ABG4.Rellich.rellichEnergy, cartGradSq,
    mul_comm (cartPartial v _ _)]

private theorem continuous_cartLaplacian {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (cartLaplacian v) := by
  let hv' : ContDiff ℝ (1+1) v := hv.of_le (by norm_num)
  unfold cartLaplacian
  apply continuous_finsetSum
  intro i _
  exact (cartPartial_contDiff (n := 0)
    ((cartPartial_contDiff (n := 1) hv' i).of_le (by norm_num)) i).continuous

private theorem continuous_rellichBottomFlux {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ) :
    Continuous (rellichBottomFlux P v ψ) := by
  have hPair : Continuous (fun p ↦ (p,P p)) := continuous_id.prodMk hP.continuous
  have hD := hP.continuous_fderiv one_ne_zero
  have h0 := (rellichComponent_contDiff hv hψ 0).continuous.comp hPair
  have h1 := (rellichComponent_contDiff hv hψ 1).continuous.comp hPair
  have h2 := (rellichComponent_contDiff hv hψ 2).continuous.comp hPair
  unfold rellichBottomFlux
  fun_prop

/-- On a smooth graph cap, the bulk Rellich integral equals the outward bottom
flux if the cutoff vanishes on the flat top and the four vertical sides. -/
theorem smoothRellich_identity {L M : ℝ} {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hTop : ∀ p ∈ rellichSquare L, P p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0) :
    (∫ w in rellichGraphCap P L M, rellichVolumeDensity v ψ w) =
      ∫ p in rellichSquare L, rellichBottomFlux P v ψ p := by
  let U := rellichComponent v ψ 0
  let V := rellichComponent v ψ 1
  let Z := rellichComponent v ψ 2
  have hU : ContDiff ℝ 1 U := rellichComponent_contDiff hv hψ 0
  have hV : ContDiff ℝ 1 V := rellichComponent_contDiff hv hψ 1
  have hZ : ContDiff ℝ 1 Z := rellichComponent_contDiff hv hψ 2
  have hDx : ∀ y z, U ((L,y),z) = 0 ∧ U ((0,y),z) = 0 := by
    intro y z
    simp [U, rellichComponent, (hψx y z).1, (hψx y z).2]
  have hDy : ∀ x z, V ((x,L),z) = 0 ∧ V ((x,0),z) = 0 := by
    intro x z
    simp [V, rellichComponent, (hψy x z).1, (hψy x z).2]
  let D := fun w : Phase × ℝ ↦ fderiv ℝ U w ((1,0),0) + fderiv ℝ V w ((0,1),0) +
      fderiv ℝ Z w ((0,0),1)
  have hDU := hU.continuous_fderiv one_ne_zero
  have hDV := hV.continuous_fderiv one_ne_zero
  have hDZ := hZ.continuous_fderiv one_ne_zero
  have hD : Continuous D := by unfold D; fun_prop
  have hVolume : rellichVolumeDensity v ψ = D := by
    funext w
    rw [rellichVolumeDensity_eq_divergence hv hψ, Fin.sum_univ_three]
    rfl
  have hMove := cappedGraphDivergence_integral_eq_flux L M hL hP hU hV hZ hDx hDy
  have hZero : (∫ p in rellichSquare L, Z (p,M)) = 0 := by
    have hK : MeasurableSet (rellichSquare L) := measurableSet_Icc
    rw [setIntegral_congr_fun hK (g := fun _ ↦ (0 : ℝ)) (fun p hp ↦ by
      simp [Z, rellichComponent, hψTop p hp]), integral_zero]
  have hBottom : (fun p ↦ Z (p,P p) -
      fderiv ℝ P p (1,0) * U (p,P p) - fderiv ℝ P p (0,1) * V (p,P p)) =
      fun p ↦ -rellichBottomFlux P v ψ p := by
    funext p
    dsimp only [U,V,Z,rellichBottomFlux]
    ring
  change (∫ p in rellichSquare L, ∫ z in P p..M, D (p,z)) =
    (∫ p in rellichSquare L, Z (p,M)) -
      ∫ p in rellichSquare L, Z (p,P p) - fderiv ℝ P p (1,0) * U (p,P p) -
        fderiv ℝ P p (0,1) * V (p,P p) at hMove
  rw [← integral_rellichGraphCap_eq_iterated hP.continuous L M hTop hD,
    hZero, hBottom, integral_neg, zero_sub, neg_neg] at hMove
  rw [hVolume]
  exact hMove

private theorem rellichTraceGradSq_eq {P : Phase → ℝ} {v : Phase × ℝ → ℝ}
    (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (p : Phase) :
    rellichTraceGradSq P v p =
      (cartPartial v 0 (p,P p) + cartPartial v 2 (p,P p) * fderiv ℝ P p (1,0))^2 +
      (cartPartial v 1 (p,P p) + cartPartial v 2 (p,P p) * fderiv ℝ P p (0,1))^2 := by
  unfold rellichTraceGradSq rellichSlopeSq
  rw [rellichGraphTrace_deriv (hP.differentiable one_ne_zero)
    (hv.differentiable (by norm_num)), rellichGraphTrace_deriv (hP.differentiable one_ne_zero)
    (hv.differentiable (by norm_num))]
  norm_num [cartPartial, cartAxis]
  ring

private theorem rellichBottomFlux_eq (P : Phase → ℝ) (v ψ : Phase × ℝ → ℝ) (p : Phase) :
    let a := cartPartial v 2 (p,P p)
    let b := cartPartial v 0 (p,P p)
    let c := cartPartial v 1 (p,P p)
    rellichBottomFlux P v ψ p = ψ (p,P p) *
      (a^2 - b^2 - c^2 - 2*a*(fderiv ℝ P p (1,0)*b + fderiv ℝ P p (0,1)*c)) := by
  norm_num [rellichBottomFlux, rellichComponent, cartGradSq, Fin.sum_univ_three]; ring

private theorem rellich_graph_weighted_energy_le {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (p : Phase)
    (hSlope : rellichSlopeSq P p ≤ 1) (hη : 0 ≤ ψ (p,P p)) :
    ψ (p,P p) * (rellichGraphJacobian P p * cartGradSq v (p,P p)) ≤
      4 * rellichBottomFlux P v ψ p + 8 * (ψ (p,P p) * rellichTraceGradSq P v p) := by
  rw [rellichBottomFlux_eq, rellichTraceGradSq_eq hP hv]
  have h := rellich_boundary_weighted_energy_le
    (fderiv ℝ P p (1,0)) (fderiv ℝ P p (0,1))
    (cartPartial v 0 (p,P p)) (cartPartial v 1 (p,P p)) (cartPartial v 2 (p,P p))
    (ψ (p,P p)) hSlope hη
  simp only [rellichGraphJacobian, rellichSlopeSq, cartGradSq, Fin.sum_univ_three, add_assoc] at h ⊢
  nlinarith only [h]


/-- The part of the cap carrying the multiplier and its gradient. -/
def rellichActiveCap (P : Phase → ℝ) (L M : ℝ) (ψ : Phase × ℝ → ℝ) : Set (Phase × ℝ) :=
  rellichGraphCap P L M ∩ tsupport ψ

/-- The part of the projected graph where the cutoff equals one. -/
def rellichTraceWindow (P : Phase → ℝ) (L : ℝ) (ψ : Phase × ℝ → ℝ) : Set Phase :=
  {p | ψ (p,P p) = 1} ∩ rellichSquare L

private theorem cartGradSq_nonneg (v : Phase × ℝ → ℝ) (w : Phase × ℝ) :
    0 ≤ cartGradSq v w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem continuous_cartPartial_of_two {v : Phase × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (i : Fin 3) : Continuous (cartPartial v i) :=
  (cartPartial_contDiff (n := 1) (hv.of_le (by norm_num)) i).continuous

theorem abs_rellichVolumeDensity_integral_le {L M K W F : ℝ}
    {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hP : Continuous P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hψBounds : ∀ w ∈ rellichGraphCap P L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ K)
    (hW : (∫ w in rellichActiveCap P L M ψ, cartGradSq v w) ≤ W)
    (hForcing : (∫ w in rellichActiveCap P L M ψ, (cartLaplacian v w)^2) ≤ F^2) :
    |∫ w in rellichGraphCap P L M, rellichVolumeDensity v ψ w| ≤
      3*K*W + 2*Real.sqrt W*F := by
  let cap := rellichGraphCap P L M
  let s := tsupport ψ
  let μ := (volume : Measure (Phase × ℝ)).restrict cap
  have hcap := isCompact_rellichGraphCap hP L M
  have hs : IsClosed s := isClosed_tsupport ψ
  have hactive : IsCompact (rellichActiveCap P L M ψ) := hcap.inter_right hs
  have hμ : μ.restrict s = volume.restrict (rellichActiveCap P L M ψ) := by
    change ((volume : Measure (Phase × ℝ)).restrict cap).restrict s = _
    rw [Measure.restrict_restrict hs.measurableSet, inter_comm]
    rfl
  have hM : ∀ᵐ w ∂μ.restrict s, w ∈ rellichActiveCap P L M ψ := by
    rw [hμ]
    exact ae_restrict_mem hactive.measurableSet
  have hva := continuous_cartPartial_of_two hv
  have hψa (i : Fin 3) : Continuous (cartPartial ψ i) :=
    (cartPartial_contDiff (n := 0) (hψ.of_le (by norm_num)) i).continuous
  have hLf := continuous_cartLaplacian hv
  have hNonneg : ∀ᵐ w ∂μ.restrict s, 0 ≤ ψ w ∧ ψ w ≤ 1 :=
    hM.mono fun w hw ↦ hψBounds w hw.1
  have hGrad : ∀ᵐ w ∂μ.restrict s,
      Real.sqrt (ABG4.Rellich.rellichEnergy (cartPartial ψ) w) ≤ K :=
    hM.mono fun w hw ↦ hψGrad w hw
  have hVanish : ∀ᵐ w ∂μ, w ∉ s → (∀ i, cartPartial ψ i w = 0) ∧ ψ w = 0 :=
    ae_of_all _ fun w hw ↦ ⟨fun i ↦ by
      rw [cartPartial, fderiv_of_notMem_tsupport ℝ hw, zero_apply],
      image_eq_zero_of_notMem_tsupport hw⟩
  have hQi : Integrable (cartGradSq v) (μ.restrict s) := by
    rw [hμ]
    have hc : Continuous (cartGradSq v) :=
      (cartGradSq_contDiff (n := 1) (hv.of_le (by norm_num))).continuous
    exact hc.continuousOn.integrableOn_compact hactive
  have hFi : Integrable (fun w ↦ (cartLaplacian v w)^2) (μ.restrict s) := by
    rw [hμ]
    exact (hLf.pow 2).continuousOn.integrableOn_compact hactive
  have hBudget : (∫ w, cartGradSq v w ∂μ.restrict s) ≤ W := by rw [hμ]; exact hW
  have hForce : (∫ w, (cartLaplacian v w)^2 ∂μ.restrict s) ≤ F^2 := by
    rw [hμ]
    exact hForcing
  exact (ABG4.Rellich.rellichBulk_integrable_and_abs_integral_le_on_active
    hs.measurableSet (2 : Fin 3) (cartPartial v) (cartPartial ψ) ψ (cartLaplacian v)
    (fun i ↦ (hva i).aestronglyMeasurable) (fun i ↦ (hψa i).aestronglyMeasurable)
    hψ.continuous.aestronglyMeasurable hLf.aestronglyMeasurable hK hF hNonneg hGrad
    hVanish hQi hFi hBudget hForce).2

private theorem continuous_rellichSlopeSq {P : Phase → ℝ} (hP : ContDiff ℝ 1 P) :
    Continuous (rellichSlopeSq P) := by
  have hD := hP.continuous_fderiv one_ne_zero
  unfold rellichSlopeSq
  fun_prop

private theorem rellichGraphJacobian_one_le (P : Phase → ℝ) (p : Phase) :
    1 ≤ rellichGraphJacobian P p := by
  have hp : 0 ≤ rellichSlopeSq P p := by unfold rellichSlopeSq; positivity
  simpa only [Real.sqrt_one, rellichGraphJacobian] using
    (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + rellichSlopeSq P p from le_add_of_nonneg_right hp))

set_option maxHeartbeats 800000 in
/-- Smooth graph trace bound with an arbitrary bound `K` on the gradient of
the multiplier. Both area integrals use the actual Cartesian gradient. -/
theorem smoothRellich_surfaceEnergy_le {L M K U₁ W F : ℝ}
    {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hTop : ∀ p ∈ rellichSquare L, P p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hψBounds : ∀ w ∈ rellichGraphCap P L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ K)
    (hW : (∫ w in rellichActiveCap P L M ψ, cartGradSq v w) ≤ W)
    (hForcing : (∫ w in rellichActiveCap P L M ψ, (cartLaplacian v w)^2) ≤ F^2)
    (hSlope : ∀ p ∈ rellichSquare L, rellichSlopeSq P p ≤ 1)
    (hTrace : ∀ p ∈ rellichSquare L, rellichTraceGradSq P v p ≤ U₁^2)
    (hArea : volume.real (rellichSquare L) ≤ 1) :
    (∫ p in rellichTraceWindow P L ψ, rellichGraphJacobian P p * cartGradSq v (p,P p)) ≤
      8*U₁^2 + 4*(3*K*W + 2*Real.sqrt W*F) := by
  let S := rellichSquare L
  let J := rellichGraphJacobian P
  let E := fun p : Phase ↦ J p * cartGradSq v (p,P p)
  let B := rellichBottomFlux P v ψ
  let ψ₀ := fun p : Phase ↦ ψ (p,P p)
  let G := rellichTraceGradSq P v
  have hS : IsCompact S := isCompact_Icc
  have hPair : Continuous (fun p ↦ (p,P p)) := continuous_id.prodMk hP.continuous
  have hJ : Continuous J :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_rellichSlopeSq hP))
  have hE : Continuous E := hJ.mul
    ((cartGradSq_contDiff (n := 1) (hv.of_le (by norm_num))).continuous.comp hPair)
  have hB : Continuous B := continuous_rellichBottomFlux hP hv hψ
  have hψ₀ : Continuous ψ₀ := hψ.continuous.comp hPair
  have hG : Continuous G := continuous_rellichSlopeSq (by
    exact (hv.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).comp (contDiff_id.prodMk hP))
  have hEi : IntegrableOn E S := hE.continuousOn.integrableOn_compact hS
  have hBi : IntegrableOn B S := hB.continuousOn.integrableOn_compact hS
  have hEGi : IntegrableOn (fun p ↦ ψ₀ p * E p) S :=
    (hψ₀.mul hE).continuousOn.integrableOn_compact hS
  have hGGi : IntegrableOn (fun p ↦ ψ₀ p * G p) S :=
    (hψ₀.mul hG).continuousOn.integrableOn_compact hS
  have hψ₀Bounds (p : Phase) (hp : p ∈ S) : 0 ≤ ψ₀ p ∧ ψ₀ p ≤ 1 :=
    hψBounds (p,P p) ⟨hp, le_rfl, hTop p hp⟩
  have hOn : (∫ p in S, ψ₀ p * E p) ≤
      4 * (∫ p in S, B p) + 8 * ∫ p in S, ψ₀ p * G p := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (hBi.const_mul 4) (hGGi.const_mul 8)]
    exact setIntegral_mono_on hEGi ((hBi.const_mul 4).add (hGGi.const_mul 8))
      hS.measurableSet fun p hp ↦
        rellich_graph_weighted_energy_le hP hv p (hSlope p hp) (hψ₀Bounds p hp).1
  have hBbudget : (∫ p in S, B p) ≤ 3*K*W + 2*Real.sqrt W*F := by
    rw [← smoothRellich_identity hL hP hv hψ hTop hψTop hψx hψy]
    exact (le_abs_self _).trans
      (abs_rellichVolumeDensity_integral_le hP.continuous hv hψ hK hF hψBounds hψGrad hW hForcing)
  have hGbudget : (∫ p in S, ψ₀ p * G p) ≤ U₁^2 := by
    have hconst : IntegrableOn (fun _ : Phase ↦ U₁^2) S :=
      continuous_const.continuousOn.integrableOn_compact hS
    calc
      _ ≤ ∫ p in S, U₁^2 := by
        apply setIntegral_mono_on hGGi hconst hS.measurableSet
        intro p hp
        have hG₀ : 0 ≤ G p := by dsimp [G, rellichTraceGradSq, rellichSlopeSq]; positivity
        exact (mul_le_of_le_one_left hG₀ (hψ₀Bounds p hp).2).trans (hTrace p hp)
      _ = volume.real S * U₁^2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ U₁^2 := mul_le_of_le_one_left (sq_nonneg U₁) hArea
  have hTarget : MeasurableSet {p | ψ₀ p = 1} :=
    (isClosed_eq hψ₀ continuous_const).measurableSet
  change (∫ p in {p | ψ₀ p = 1} ∩ S, E p) ≤ _
  have hWindow : (∫ p in {p | ψ₀ p = 1} ∩ S, E p) ≤ ∫ p in S, ψ₀ p * E p := by
    rw [← Measure.restrict_restrict hTarget, ← integral_indicator hTarget]
    refine setIntegral_mono_on (hEi.indicator hTarget) hEGi hS.measurableSet fun p hp ↦ ?_
    by_cases ht : ψ₀ p = 1
    · rw [indicator_of_mem (show p ∈ {q | ψ₀ q = 1} from ht), ht, one_mul]
    · rw [indicator_of_notMem (show p ∉ {q | ψ₀ q = 1} from ht)]
      exact mul_nonneg (hψ₀Bounds p hp).1
        (mul_nonneg (Real.sqrt_nonneg _) (cartGradSq_nonneg v _))
  linarith [hWindow, hOn, hBbudget, hGbudget]

/-- The smooth R42 boundary bound, in surface area and projected area. -/
theorem smoothRellich_R42_trace_bound {L M U₁ W F : ℝ}
    {P : Phase → ℝ} {v ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hP : ContDiff ℝ 1 P) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hTop : ∀ p ∈ rellichSquare L, P p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hW₀ : 0 ≤ W) (hF : 0 ≤ F)
    (hψBounds : ∀ w ∈ rellichGraphCap P L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hW : (∫ w in rellichActiveCap P L M ψ, cartGradSq v w) ≤ W)
    (hForcing : (∫ w in rellichActiveCap P L M ψ, (cartLaplacian v w)^2) ≤ F^2)
    (hSlope : ∀ p ∈ rellichSquare L, rellichSlopeSq P p ≤ 1)
    (hTrace : ∀ p ∈ rellichSquare L, rellichTraceGradSq P v p ≤ U₁^2)
    (hArea : volume.real (rellichSquare L) ≤ 1) :
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    (∫ p in rellichTraceWindow P L ψ, rellichGraphJacobian P p * cartGradSq v (p,P p)) ≤ R ∧
      (∫ p in rellichTraceWindow P L ψ, cartGradSq v (p,P p)) ≤ R := by
  have hBound := smoothRellich_surfaceEnergy_le hL hP hv hψ hTop hψTop hψx hψy
    (by norm_num : (0 : ℝ) ≤ 512) hF hψBounds hψGrad hW hForcing hSlope hTrace hArea
  have hRF : 0 ≤ Real.sqrt W * F := mul_nonneg (Real.sqrt_nonneg _) hF
  have hB : (∫ p in rellichTraceWindow P L ψ, rellichGraphJacobian P p * cartGradSq v (p,P p)) ≤
      64*(U₁^2 + 512*W + 2*Real.sqrt W*F) := by
    nlinarith only [hBound, hRF, hW₀, sq_nonneg U₁]
  refine ⟨hB, ?_⟩
  have hPair : Continuous (fun p ↦ (p,P p)) := continuous_id.prodMk hP.continuous
  have hJ : Continuous (rellichGraphJacobian P) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_rellichSlopeSq hP))
  have hq : Continuous (fun p ↦ cartGradSq v (p,P p)) :=
    (cartGradSq_contDiff (n := 1) (hv.of_le (by norm_num))).continuous.comp hPair
  have hψ₀ : Continuous (fun p ↦ ψ (p,P p)) := hψ.continuous.comp hPair
  have hS : IsCompact (rellichSquare L) := isCompact_Icc
  have hT : IsCompact (rellichTraceWindow P L ψ) := hS.inter_left (isClosed_eq hψ₀ continuous_const)
  calc
    (∫ p in rellichTraceWindow P L ψ, cartGradSq v (p,P p)) ≤
        ∫ p in rellichTraceWindow P L ψ, rellichGraphJacobian P p * cartGradSq v (p,P p) := by
      apply setIntegral_mono_on (hq.continuousOn.integrableOn_compact hT)
        ((hJ.mul hq).continuousOn.integrableOn_compact hT) hT.measurableSet
      intro p _
      have h := mul_le_mul_of_nonneg_right (rellichGraphJacobian_one_le P p)
        (cartGradSq_nonneg v (p,P p))
      rwa [one_mul] at h
    _ ≤ _ := hB

#print axioms measurePreserving_cartCoordinates
#print axioms rellichComponent_eq_physical_vector
#print axioms smoothRellich_identity
#print axioms abs_rellichVolumeDensity_integral_le
#print axioms smoothRellich_surfaceEnergy_le
#print axioms smoothRellich_R42_trace_bound


end

end ABG4.Periodic
