module

public import ABG4.RellichPolyhedralDivergence

/-!
# Rellich's estimate with a second cutoff on a finite affine graph

The integration region stays fixed. The second cutoff can remove the edges
and vertices of the graph from the support of the Rellich field.
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open ABG4.PhysicalStage ABG4.Rellich

noncomputable section

/-- Additional bulk term when the usual multiplier is multiplied by a
second cutoff. -/
def rellichCutoffError (v ψ χ : Phase × ℝ → ℝ) (w : Phase × ℝ) : ℝ :=
  ∑ i : Fin 3, cartPartial χ i w * rellichComponent v ψ i w

theorem rellichVolumeDensity_mul_cutoff {v ψ χ : Phase × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hχ : ContDiff ℝ 1 χ) (w : Phase × ℝ) :
    rellichVolumeDensity v (χ * ψ) w =
      χ w * rellichVolumeDensity v ψ w + rellichCutoffError v ψ χ w := by
  have hD (i : Fin 3) : cartPartial (χ * ψ) i w =
      cartPartial χ i w * ψ w + χ w * cartPartial ψ i w := by
    unfold cartPartial
    rw [fderiv_mul (hχ.differentiable one_ne_zero w) (hψ.differentiable one_ne_zero w)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [rellichCutoffError, rellichVolumeDensity, rellichBulk, rellichEnergy,
    rellichComponent, hD, Pi.mul_apply, Fin.sum_univ_three]
  norm_num [cartGradSq, Fin.sum_univ_three]
  ring

private theorem continuous_rellichVolumeDensity {v ψ : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ) :
    Continuous (rellichVolumeDensity v ψ) := by
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  have hA (i : Fin 3) : Continuous (cartPartial v i) :=
    (cartPartial_contDiff hv' i).continuous
  have hB (i : Fin 3) : Continuous (cartPartial ψ i) :=
    (cartPartial_contDiff (n := 0) (hψ.of_le (by norm_num)) i).continuous
  have hDelta : Continuous (cartLaplacian v) := continuous_finsetSum _ fun i _ ↦
    (cartPartial_contDiff (n := 0)
      ((cartPartial_contDiff hv' i).of_le (by norm_num)) i).continuous
  unfold rellichVolumeDensity rellichBulk rellichEnergy
  have hQ : Continuous (fun w ↦ ∑ i : Fin 3, cartPartial v i w ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ (hA i).pow 2
  have hS : Continuous (fun w ↦ ∑ i : Fin 3, cartPartial v i w * cartPartial ψ i w) :=
    continuous_finsetSum _ fun i _ ↦ (hA i).mul (hB i)
  fun_prop

/-- Rellich flux on a finite affine cap for a field smooth across the support
of the multiplier, with zero top and side flux. -/
theorem capProfile_rellich_identity (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {L M : ℝ} {v ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hTop : ∀ p ∈ rellichSquare L, (P.height ∘ rellichHorizontalPoint) p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0) :
    let H := P.height ∘ rellichHorizontalPoint
    (∫ w in rellichGraphCap H L M, rellichVolumeDensity v ψ w) =
      ∫ p in rellichSquare L, rellichBottomFlux H v ψ p := by
  intro H
  let U := rellichComponent v ψ 0
  let V := rellichComponent v ψ 1
  let Z := rellichComponent v ψ 2
  have hx (y z : ℝ) : U ((L,y),z) = 0 ∧ U ((0,y),z) = 0 := by
    simp [U, rellichComponent, (hψx y z).1, (hψx y z).2]
  have hy (x z : ℝ) : V ((x,L),z) = 0 ∧ V ((x,0),z) = 0 := by
    simp [V, rellichComponent, (hψy x z).1, (hψy x z).2]
  have h := capProfile_cappedGraphDivergence_integral_eq_flux P hLip φ hφ L M hL hTop
    (rellichComponent_contDiff hv hψ 0) (rellichComponent_contDiff hv hψ 1)
    (rellichComponent_contDiff hv hψ 2) hx hy
  have hDiv (w : Phase × ℝ) :
      fderiv ℝ U w ((1,0),0) + fderiv ℝ V w ((0,1),0) +
        fderiv ℝ Z w ((0,0),1) = rellichVolumeDensity v ψ w := by
    change cartPartial (rellichComponent v ψ 0) 0 w +
      cartPartial (rellichComponent v ψ 1) 1 w +
      cartPartial (rellichComponent v ψ 2) 2 w = _
    have hd := rellichComponent_divergence hv hψ w
    rw [Fin.sum_univ_three] at hd
    rw [hd]
    simp only [rellichVolumeDensity, rellichBulk, rellichEnergy, cartGradSq,
      mul_comm (cartPartial v _ w)]
  have hZero : (∫ p in rellichSquare L, Z (p,M)) = 0 := by
    have hS : MeasurableSet (rellichSquare L) := measurableSet_Icc
    rw [setIntegral_congr_fun hS (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
    exact fun p hp ↦ by simp [Z, rellichComponent, hψTop p hp]
  have hBottom (p : Phase) :
      Z (p,H p) - fderiv ℝ H p (1,0) * U (p,H p) -
        fderiv ℝ H p (0,1) * V (p,H p) = -rellichBottomFlux H v ψ p := by
    unfold U V Z rellichBottomFlux
    ring
  rw [hZero, integral_congr_ae (ae_of_all _ hDiv),
    integral_congr_ae (ae_of_all _ hBottom), integral_neg, zero_sub, neg_neg] at h
  exact h

private theorem rellichCutoffTrace_pointwise {H : Phase → ℝ} {v η : Phase × ℝ → ℝ}
    (hv : Differentiable ℝ v) (p : Phase) (hH : DifferentiableAt ℝ H p)
    (hSlope : rellichSlopeSq H p ≤ 1) (hη : 0 ≤ η (p,H p)) :
    η (p,H p) * (rellichGraphJacobian H p * cartGradSq v (p,H p)) ≤
      4 * rellichBottomFlux H v η p + 8 * (η (p,H p) * rellichTraceGradSq H v p) := by
  let A := fderiv ℝ H p
  have hGraph : HasFDerivAt (fun q : Phase ↦ (q,H q))
      ((ContinuousLinearMap.id ℝ Phase).prod A) p :=
    (hasFDerivAt_id p).prodMk hH.hasFDerivAt
  have htrace (e : Phase) :
      fderiv ℝ (rellichGraphTrace H v) p e =
        fderiv ℝ v (p,H p) (e,0) + A e * cartPartial v 2 (p,H p) := by
    have h := ((hv (p,H p)).hasFDerivAt.comp p hGraph).fderiv
    change fderiv ℝ (rellichGraphTrace H v) p = _ at h
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    have hSplit : (e, A e) = (e, (0 : ℝ)) + (A e) • (((0,0) : Phase),(1:ℝ)) := by
      ext <;> simp
    rw [hSplit, map_add, map_smul]
    rfl
  have hb := rellich_boundary_weighted_energy_le (fderiv ℝ H p (1,0))
    (fderiv ℝ H p (0,1)) (cartPartial v 0 (p,H p))
    (cartPartial v 1 (p,H p)) (cartPartial v 2 (p,H p)) (η (p,H p)) hSlope hη
  simp only [rellichGraphJacobian, rellichTraceGradSq, rellichSlopeSq, rellichBottomFlux,
    rellichComponent, cartGradSq, Fin.sum_univ_three, htrace, A]
  norm_num
  change _ ≤ _ + 8 * (η (p,H p) *
    ((cartPartial v 0 (p,H p) + _ * _) ^ 2 + (cartPartial v 1 (p,H p) + _ * _) ^ 2))
  rw [← add_assoc]
  nlinarith only [hb]

private theorem integrableOn_graphDerivative_eval {H : Phase → ℝ} {L : ℝ}
    {R : ℝ} (hR : ∀ p, ‖fderiv ℝ H p‖ ≤ R)
    {G : Phase × (Phase →L[ℝ] ℝ) → ℝ} (hG : Continuous G) :
    IntegrableOn (fun p ↦ G (p, fderiv ℝ H p)) (rellichSquare L) := by
  let K := rellichSquare L
  let μ : Measure Phase := volume.restrict K
  let Q := K ×ˢ Metric.closedBall (0 : Phase →L[ℝ] ℝ) R
  have hK : IsCompact K := isCompact_Icc
  have hQ : IsCompact Q := hK.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hG.continuousOn
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  apply (integrable_const (μ := μ) C).mono'
    (hG.measurable.comp (measurable_id.prodMk (measurable_fderiv ℝ H))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact hC _ ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using hR p⟩

/-- A fixed-cap Rellich bound after removing neighborhoods of the edge
set. The signed seam error is exactly the derivative term contributed by
the second cutoff. -/
theorem capProfile_cutoff_trace_bound (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {L M U₁ B : ℝ} {v ψ χ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ)
    (hχ : ContDiff ℝ 1 χ)
    (hTop : ∀ p ∈ rellichSquare L, (P.height ∘ rellichHorizontalPoint) p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hχBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ χ w ∧ χ w ≤ 1)
    (hBulk : (∫ w in rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      χ w * rellichVolumeDensity v ψ w) ≤ B)
    (hTrace : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichSquare L),
        (χ * ψ) (p,H p) ≠ 0 → rellichTraceGradSq H v p ≤ U₁^2)
    (hArea : volume.real (rellichSquare L) ≤ 1) :
    let H := P.height ∘ rellichHorizontalPoint
    let E := fun p ↦ χ (p,H p) * (rellichGraphJacobian H p * cartGradSq v (p,H p))
    IntegrableOn E (rellichTraceWindow H L ψ) ∧
      (∫ p in rellichTraceWindow H L ψ, E p) ≤
        8*U₁^2 + 4*B + 4*∫ w in rellichGraphCap H L M, rellichCutoffError v ψ χ w := by
  intro H E
  let S := rellichSquare L
  let U := rellichTraceWindow H L ψ
  let η := χ * ψ
  let hPair : Phase → Phase × ℝ := fun p ↦ (p,H p)
  let μ : Measure Phase := volume.restrict S
  let cap := rellichGraphCap H L M
  let weight := fun p ↦ η (hPair p) * (rellichGraphJacobian H p * cartGradSq v (hPair p))
  let tangential := fun p ↦ η (hPair p) * rellichTraceGradSq H v p
  have hHi : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hCap := isCompact_rellichGraphCap hHi L M
  have hS : IsCompact S := isCompact_Icc
  have hPairCont : Continuous hPair := continuous_id.prodMk hHi
  have hη : ContDiff ℝ 1 η := hχ.mul hψ
  have hv' : ContDiff ℝ (1+1) v := hv.of_le (by norm_num)
  have hQ : Continuous (cartGradSq v) := (cartGradSq_contDiff hv').continuous
  have hA (i : Fin 3) : Continuous (cartPartial v i) :=
    (cartPartial_contDiff hv' i).continuous
  have hR (p : Phase) : ‖fderiv ℝ H p‖ ≤ ‖rellichHorizontalPoint‖ := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := p) ℝ
      (hLip.comp rellichHorizontalPoint.lipschitzWith)
  have hE ψ₀ (hψ₀ : Continuous ψ₀) : Integrable
      (fun p : Phase ↦ ψ₀ (hPair p) *
        (rellichGraphJacobian H p * cartGradSq v (hPair p))) μ := by
    let G := fun q : Phase × (Phase →L[ℝ] ℝ) ↦ ψ₀ (hPair q.1) *
      (Real.sqrt (1 + (q.2 (1,0))^2 + (q.2 (0,1))^2) * cartGradSq v (hPair q.1))
    have hG : Continuous G := by
      unfold G
      fun_prop
    have hh : Integrable (fun p ↦ G (p, fderiv ℝ H p)) μ :=
      integrableOn_graphDerivative_eval (L := L) hR hG
    apply hh.congr
    filter_upwards [] with p
    simp only [G, rellichGraphJacobian, rellichSlopeSq, add_assoc]
  have hWi : Integrable weight μ := hE η hη.continuous
  have hEi : Integrable E μ := hE χ hχ.continuous
  have hBi : Integrable (rellichBottomFlux H v η) μ := by
    let G := fun q : Phase × (Phase →L[ℝ] ℝ) ↦
      q.2 (1,0) * rellichComponent v η 0 (hPair q.1) +
      q.2 (0,1) * rellichComponent v η 1 (hPair q.1) - rellichComponent v η 2 (hPair q.1)
    have hC (i : Fin 3) : Continuous (rellichComponent v η i) :=
      (rellichComponent_contDiff hv hη i).continuous
    exact integrableOn_graphDerivative_eval (L := L) hR (show Continuous G by
      unfold G
      fun_prop)
  have hTraceBounds : ∀ᵐ p ∂μ, 0 ≤ tangential p ∧ tangential p ≤ U₁^2 := by
    filter_upwards [ae_restrict_mem hS.measurableSet, hTrace] with p hp ht
    have hw : hPair p ∈ cap := ⟨hp, le_rfl, hTop p hp⟩
    have hBounds : 0 ≤ η (hPair p) ∧ η (hPair p) ≤ 1 :=
      ⟨mul_nonneg (hχBounds _ hw).1 (hψBounds _ hw).1,
        (mul_le_of_le_one_left (hψBounds _ hw).1 (hχBounds _ hw).2).trans (hψBounds _ hw).2⟩
    have hPos : 0 ≤ rellichTraceGradSq H v p := by
      unfold rellichTraceGradSq rellichSlopeSq
      positivity
    refine ⟨mul_nonneg hBounds.1 hPos, ?_⟩
    by_cases hz : η (hPair p) = 0
    · simpa [tangential,hz] using sq_nonneg U₁
    · exact (mul_le_of_le_one_left hPos hBounds.2).trans (ht hz)
  have hTangMeas : Measurable tangential := by
    have h1 := measurable_fderiv_apply_const ℝ (rellichGraphTrace H v) ((1,0) : Phase)
    have h2 := measurable_fderiv_apply_const ℝ (rellichGraphTrace H v) ((0,1) : Phase)
    exact (hη.continuous.comp hPairCont).measurable.mul
      ((h1.pow_const 2).add (h2.pow_const 2))
  have hConst : Integrable (fun _ : Phase ↦ U₁^2) μ :=
    continuous_const.continuousOn.integrableOn_compact hS
  have hTi : Integrable tangential μ :=
    hConst.mono_nonneg hTangMeas.aestronglyMeasurable (hTraceBounds.mono fun _ h ↦ h.1)
      (hTraceBounds.mono fun _ h ↦ h.2)
  have hTb : (∫ p, tangential p ∂μ) ≤ U₁^2 := by
    calc
      _ ≤ ∫ p, U₁^2 ∂μ := integral_mono_ae hTi hConst (hTraceBounds.mono fun _ h ↦ h.2)
      _ = volume.real S * U₁^2 := by
        change (∫ p in S, U₁^2) = _
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ U₁^2 := mul_le_of_le_one_left (sq_nonneg _) hArea
  have hDiffer := measurePreserving_rellichHorizontalPoint.quasiMeasurePreserving.ae
    (hLip.ae_differentiableAt (μ := volume))
  have hTraceI : (∫ p, weight p ∂μ) ≤
      4 * (∫ p, rellichBottomFlux H v η p ∂μ) + 8 * (∫ p, tangential p ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (hBi.const_mul 4) (hTi.const_mul 8)]
    apply integral_mono_ae hWi ((hBi.const_mul 4).add (hTi.const_mul 8))
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hDiffer] with p hp hd
    have hw : hPair p ∈ cap := ⟨hp, le_rfl, hTop p hp⟩
    have hn : ‖fderiv ℝ P.height (rellichHorizontalPoint p)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz (x₀ := rellichHorizontalPoint p) ℝ hLip
    have hs : rellichSlopeSq H p ≤ 1 := by
      rw [rellichSlopeSq_comp_horizontalPoint p hd]
      nlinarith [norm_nonneg (fderiv ℝ P.height (rellichHorizontalPoint p))]
    exact rellichCutoffTrace_pointwise (hv.differentiable (by norm_num)) p
      (hd.comp p rellichHorizontalPoint.differentiableAt) hs
      (mul_nonneg (hχBounds _ hw).1 (hψBounds _ hw).1)
  have hI := capProfile_rellich_identity P hLip φ hφ hL hv hη hTop
    (fun p hp ↦ by simp [η, hψTop p hp])
    (fun y z ↦ by simp [η, (hψx y z).1, (hψx y z).2])
    (fun x z ↦ by simp [η, (hψy x z).1, (hψy x z).2])
  have hBulkInt : IntegrableOn (fun w ↦ χ w * rellichVolumeDensity v ψ w) cap :=
    (hχ.continuous.mul (continuous_rellichVolumeDensity hv hψ)).continuousOn.integrableOn_compact hCap
  have hErrInt : IntegrableOn (rellichCutoffError v ψ χ) cap := by
    have hb (i : Fin 3) := (cartPartial_contDiff (n := 0)
      (hχ.of_le (by norm_num)) i).continuous
    have hc (i : Fin 3) := (rellichComponent_contDiff hv hψ i).continuous
    exact (continuous_finsetSum _ fun i _ ↦ (hb i).mul (hc i)).continuousOn.integrableOn_compact hCap
  have hFlux : (∫ p, rellichBottomFlux H v η p ∂μ) ≤
      B + ∫ w in cap, rellichCutoffError v ψ χ w := by
    change (∫ w in cap, rellichVolumeDensity v η w) =
      ∫ p, rellichBottomFlux H v η p ∂μ at hI
    rw [← hI, integral_congr_ae (ae_of_all _ (rellichVolumeDensity_mul_cutoff (v := v) hψ hχ)),
      integral_add hBulkInt hErrInt]
    exact add_le_add hBulk le_rfl
  let Q := {p | ψ (hPair p) = 1}
  have hQP : MeasurableSet Q := (isClosed_eq (hψ.continuous.comp hPairCont)
    continuous_const).measurableSet
  have hUeq : volume.restrict U = μ.restrict Q := by
    rw [Measure.restrict_restrict hQP]
    rfl
  have hUi : IntegrableOn E U := by
    change Integrable E (volume.restrict U)
    rw [hUeq]
    exact hEi.restrict
  have hBefore : (∫ p in U, E p) ≤ ∫ p, weight p ∂μ := by
    rw [hUeq, ← integral_indicator hQP]
    apply integral_mono_ae (hEi.indicator hQP) hWi
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    have hw : hPair p ∈ cap := ⟨hp, le_rfl, hTop p hp⟩
    by_cases ht : p ∈ Q
    · rw [indicator_of_mem ht]
      have ht' : ψ (hPair p) = 1 := ht
      simp [E,weight,η,hPair,show ψ (p,H p) = 1 from ht']
    · rw [indicator_of_notMem ht]
      exact mul_nonneg (mul_nonneg (hχBounds _ hw).1 (hψBounds _ hw).1)
        (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact ⟨hUi, by linarith⟩

/-- Passing to the whole projected face window requires just agreement
with the one-sided squared gradient where the second cutoff is nonzero
and convergence to zero of the integrated additional bulk term.
In particular the conclusion supplies integrability at the seams. -/
theorem capProfile_R42_trace_bound_of_cutoffs (P : CapProfile)
    (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {L M U₁ W F : ℝ} {ψ : Phase × ℝ → ℝ}
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hTop : ∀ p ∈ rellichSquare L, (P.height ∘ rellichHorizontalPoint) p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (v χ : ℕ → Phase × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ 2 (v j)) (hχ : ∀ j, ContDiff ℝ 1 (χ j))
    (hχBounds : ∀ j w, w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M →
      0 ≤ χ j w ∧ χ j w ≤ 1)
    (hBulk : ∀ j, (∫ w in rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      χ j w * rellichVolumeDensity (v j) ψ w) ≤ 3*512*W + 2*Real.sqrt W*F)
    (hTrace : let H := P.height ∘ rellichHorizontalPoint
      ∀ j, ∀ᵐ p ∂volume.restrict (rellichSquare L),
        ((χ j) * ψ) (p,H p) ≠ 0 → rellichTraceGradSq H (v j) p ≤ U₁^2)
    (hErr : Tendsto (fun j ↦ ∫ w in rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      rellichCutoffError (v j) ψ (χ j) w) atTop (𝓝 0))
    (q : Phase → ℝ)
    (hqM : AEMeasurable q (volume.restrict
      (rellichTraceWindow (P.height ∘ rellichHorizontalPoint) L ψ)))
    (hq : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ), 0 ≤ q p)
    (hAgree : let H := P.height ∘ rellichHorizontalPoint
      ∀ j, ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        χ j (p,H p) ≠ 0 → cartGradSq (v j) (p,H p) = q p)
    (hχlim : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        Tendsto (fun j ↦ χ j (p,H p)) atTop (𝓝 1)) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
  intro H U R
  let B := 3*512*W + 2*Real.sqrt W*F
  let A := 8*U₁^2 + 4*B
  let μ : Measure Phase := volume.restrict U
  let J := rellichGraphJacobian H
  let C := fun j p ↦ χ j (p,H p)
  let err := fun j ↦ 4*∫ w in rellichGraphCap H L M, rellichCutoffError (v j) ψ (χ j) w
  have hP : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hU : MeasurableSet U := (isClosed_eq
    (hψ.continuous.comp (continuous_id.prodMk hP)) continuous_const).measurableSet.inter
    measurableSet_Icc
  have hC (j : ℕ) : ∀ᵐ p ∂μ, 0 ≤ C j p := by
    filter_upwards [ae_restrict_mem hU] with p hp
    exact (hχBounds j (p,H p) ⟨hp.2, le_rfl, hTop p hp.2⟩).1
  have hInt (j : ℕ) :
      Integrable (fun p ↦ C j p * (J p * q p)) μ ∧
        (∫ p, C j p * (J p * q p) ∂μ) ≤ A + err j := by
    have hj := capProfile_cutoff_trace_bound P hLip φ hφ hL (hv j) hψ (hχ j) hTop
      hψTop hψx hψy hψBounds (hχBounds j) (hBulk j) (hTrace j) hArea
    have hEq : (fun p ↦ C j p * (J p * cartGradSq (v j) (p,H p))) =ᵐ[μ]
        (fun p ↦ C j p * (J p * q p)) := by
      filter_upwards [hAgree j] with p hp
      by_cases hz : C j p = 0
      · simp [hz]
      · rw [hp hz]
    refine ⟨hj.1.congr hEq, ?_⟩
    rw [← integral_congr_ae hEq]
    exact hj.2
  have hJE : ∀ᵐ p ∂μ, 0 ≤ J p * q p := hq.mono fun _ hp ↦ mul_nonneg (Real.sqrt_nonneg _) hp
  have hEm : AEMeasurable (fun p ↦ J p * q p) μ :=
    (measurable_rellichGraphJacobian H).aemeasurable.mul hqM
  have hA : 0 ≤ A := by dsimp [A,B]; positivity
  have hErr' : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero] using hErr.const_mul 4
  obtain ⟨hEi,hEB⟩ := traceEnergy_le_of_cutoff_exhaustion hEm hJE C hC hχlim hA err hErr'
    (fun j ↦ (hInt j).1) (fun j ↦ (hInt j).2)
  have hJle : ∀ᵐ p ∂μ, q p ≤ J p * q p := hq.mono fun p hp ↦ by
    have hs : 0 ≤ rellichSlopeSq H p := by unfold rellichSlopeSq; positivity
    have hj : 1 ≤ J p := by
      simpa only [J, rellichGraphJacobian, Real.sqrt_one] using
        Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + rellichSlopeSq H p by linarith)
    exact le_mul_of_one_le_left hp hj
  have hqi : Integrable q μ := hEi.mono_nonneg hqM.aestronglyMeasurable hq hJle
  have hqB : (∫ p, q p ∂μ) ≤ ∫ p, J p * q p ∂μ := integral_mono_ae hqi hEi hJle
  have hAR : A ≤ R := by
    dsimp [A,B,R]
    nlinarith [sq_nonneg U₁, mul_nonneg (Real.sqrt_nonneg W) hF]
  exact ⟨hqi, hEi, hEB.trans hAR, hqB.trans (hEB.trans hAR)⟩

/-- The additional Rellich cutoff term is controlled by the first derivative
of the seam cutoff times the usual Dirichlet energy density. -/
theorem abs_rellichCutoffError_le (v ψ χ : Phase × ℝ → ℝ) (w : Phase × ℝ) :
    |rellichCutoffError v ψ χ w| ≤
      3 * (|ψ w| * Real.sqrt (cartGradSq χ w) * cartGradSq v w) := by
  have hbulk := abs_rellichBulk_le (2 : Fin 3) (cartPartial v) (cartPartial χ)
    (fun _ ↦ 0) (fun _ ↦ 0) w (by simp) (by simp) (K := Real.sqrt (cartGradSq χ w)) le_rfl
  have hEq : rellichCutoffError v ψ χ w =
      ψ w * rellichBulk (2 : Fin 3) (cartPartial v) (cartPartial χ)
        (fun _ ↦ 0) (fun _ ↦ 0) w := by
    simp only [rellichCutoffError, rellichComponent, rellichBulk, rellichEnergy,
      cartGradSq, Fin.sum_univ_three]
    norm_num
    ring
  rw [hEq, abs_mul]
  have h := mul_le_mul_of_nonneg_left hbulk (abs_nonneg (ψ w))
  dsimp only [rellichEnergy] at h
  change _ ≤ _
  simpa only [abs_zero, mul_zero, add_zero, cartGradSq, mul_left_comm, mul_assoc] using h

private theorem continuous_cartLaplacian_of_two {v : Phase × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (cartLaplacian v) := by
  have hv' : ContDiff ℝ (1 + 1) v := hv.of_le (by norm_num)
  exact continuous_finsetSum _ fun i _ ↦ (cartPartial_contDiff (n := 0)
    ((cartPartial_contDiff hv' i).of_le (by norm_num)) i).continuous

/-- The bulk part with an extra cutoff still has the original multiplier
bound when Dirichlet and forcing integrals are weighted by that cutoff. -/
theorem abs_rellichVolumeDensity_weighted_integral_le {L M K W F : ℝ}
    {H : Phase → ℝ} {v ψ χ : Phase × ℝ → ℝ}
    (hH : Continuous H) (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 1 ψ) (hχ : Continuous χ)
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hχ₀ : ∀ w ∈ rellichGraphCap H L M, 0 ≤ χ w)
    (hψBounds : ∀ w ∈ rellichGraphCap H L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap H L M ψ, Real.sqrt (cartGradSq ψ w) ≤ K)
    (hW : (∫ w in rellichActiveCap H L M ψ, χ w * cartGradSq v w) ≤ W)
    (hForcing : (∫ w in rellichActiveCap H L M ψ, χ w * (cartLaplacian v w)^2) ≤ F^2) :
    |∫ w in rellichGraphCap H L M, χ w * rellichVolumeDensity v ψ w| ≤
      3*K*W + 2*Real.sqrt W*F := by
  let cap := rellichGraphCap H L M
  let μ : Measure (Phase × ℝ) := volume.restrict cap
  let s := tsupport ψ
  let active := rellichActiveCap H L M ψ
  let a (i : Fin 3) := fun w ↦ Real.sqrt (χ w) * cartPartial v i w
  let f := fun w ↦ Real.sqrt (χ w) * cartLaplacian v w
  have hCap := isCompact_rellichGraphCap hH L M
  have hs := isClosed_tsupport ψ
  have hactive : IsCompact active := hCap.inter_right hs
  have hμ : μ.restrict s = volume.restrict active := by
    dsimp [μ,active,rellichActiveCap]
    rw [Measure.restrict_restrict hs.measurableSet, inter_comm]
  have hAdm := ae_restrict_mem (μ := volume) hactive.measurableSet
  have hVanish : ∀ᵐ w ∂μ, w ∉ s → (∀ i, cartPartial ψ i w = 0) ∧ ψ w = 0 :=
    ae_of_all _ fun w hw ↦ ⟨fun i ↦ by
      rw [cartPartial, fderiv_of_notMem_tsupport ℝ hw, zero_apply],
      image_eq_zero_of_notMem_tsupport hw⟩
  have hv' : ContDiff ℝ (1+1) v := hv.of_le (by norm_num)
  have ha (i : Fin 3) : Continuous (a i) :=
    (Real.continuous_sqrt.comp hχ).mul (cartPartial_contDiff hv' i).continuous
  have hb (i : Fin 3) : Continuous (cartPartial ψ i) :=
    (cartPartial_contDiff (n := 0) (hψ.of_le (by norm_num)) i).continuous
  have hf : Continuous f := (Real.continuous_sqrt.comp hχ).mul (continuous_cartLaplacian_of_two hv)
  have hAi : Integrable (rellichEnergy a) (μ.restrict s) := by
    rw [hμ]
    exact (continuous_finsetSum _ fun i _ ↦ (ha i).pow 2).continuousOn.integrableOn_compact hactive
  have hFi : Integrable (fun w ↦ f w ^ 2) (μ.restrict s) := by
    rw [hμ]
    exact (hf.pow 2).continuousOn.integrableOn_compact hactive
  have hE (w : Phase × ℝ) (hw : w ∈ cap) : rellichEnergy a w = χ w * cartGradSq v w := by
    unfold rellichEnergy cartGradSq a
    simp only [mul_pow, Real.sq_sqrt (hχ₀ w hw), Finset.mul_sum]
  have hFs (w : Phase × ℝ) (hw : w ∈ cap) : f w ^ 2 = χ w * (cartLaplacian v w)^2 := by
    simp only [f, mul_pow, Real.sq_sqrt (hχ₀ w hw)]
  have hAb : (∫ w, rellichEnergy a w ∂μ.restrict s) ≤ W := by
    rw [hμ, integral_congr_ae (hAdm.mono fun w hw ↦ hE w hw.1)]
    exact hW
  have hFb : (∫ w, f w ^ 2 ∂μ.restrict s) ≤ F^2 := by
    rw [hμ, integral_congr_ae (hAdm.mono fun w hw ↦ hFs w hw.1)]
    exact hForcing
  have hBounds : ∀ᵐ w ∂μ.restrict s, 0 ≤ ψ w ∧ ψ w ≤ 1 := by
    rw [hμ]
    exact hAdm.mono fun w hw ↦ hψBounds w hw.1
  have hGrad : ∀ᵐ w ∂μ.restrict s, Real.sqrt (rellichEnergy (cartPartial ψ) w) ≤ K := by
    rw [hμ]
    exact hAdm.mono fun w hw ↦ hψGrad w hw
  have hB := (rellichBulk_integrable_and_abs_integral_le_on_active hs.measurableSet (2 : Fin 3)
    a (cartPartial ψ) ψ f (fun i ↦ (ha i).aestronglyMeasurable)
    (fun i ↦ (hb i).aestronglyMeasurable) hψ.continuous.aestronglyMeasurable
    hf.aestronglyMeasurable hK hF hBounds hGrad hVanish hAi hFi hAb hFb).2
  have hEq : rellichBulk (2 : Fin 3) a (cartPartial ψ) ψ f =ᵐ[μ]
      (fun w ↦ χ w * rellichVolumeDensity v ψ w) := by
    filter_upwards [ae_restrict_mem hCap.measurableSet] with w hw
    have hχw := Real.sq_sqrt (hχ₀ w hw)
    simp only [rellichVolumeDensity, rellichBulk, rellichEnergy, a, f, Fin.sum_univ_three]
    conv_rhs => rw [← hχw]
    ring
  rw [integral_congr_ae hEq] at hB
  exact hB

/-- Vanishing weighted Dirichlet energy on the cutoff collars implies
vanishing signed seam error. -/
theorem tendsto_rellichCutoffError_of_seam_energy {L M : ℝ} {H : Phase → ℝ}
    (hH : Continuous H) {ψ : Phase × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (v χ : ℕ → Phase × ℝ → ℝ) (hv : ∀ j, ContDiff ℝ 2 (v j))
    (hχ : ∀ j, ContDiff ℝ 1 (χ j))
    (hSeam : Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
      |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq (v j) w) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
      rellichCutoffError (v j) ψ (χ j) w) atTop (𝓝 0) := by
  let cap := rellichGraphCap H L M
  let μ : Measure (Phase × ℝ) := volume.restrict cap
  let e (j : ℕ) := fun w ↦ |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq (v j) w
  have hCap := isCompact_rellichGraphCap hH L M
  have hInt (j : ℕ) : Integrable (e j) μ := by
    have hv' : ContDiff ℝ (1+1) (v j) := (hv j).of_le (by norm_num)
    have hχ' : ContDiff ℝ (0+1) (χ j) := (hχ j).of_le (by norm_num)
    have he : Continuous (e j) := (hψ.continuous.abs.mul
      (Real.continuous_sqrt.comp (cartGradSq_contDiff hχ').continuous)).mul
      (cartGradSq_contDiff hv').continuous
    exact he.continuousOn.integrableOn_compact hCap
  have hAbs (j : ℕ) :
      ‖∫ w, rellichCutoffError (v j) ψ (χ j) w ∂μ‖ ≤ 3 * ∫ w, e j w ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hInt j).const_mul 3) (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]
      exact abs_rellichCutoffError_le (v j) ψ (χ j) w)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hAbs
    (by simpa only [mul_zero] using hSeam.const_mul 3)

#print axioms rellichVolumeDensity_mul_cutoff
#print axioms capProfile_rellich_identity
#print axioms capProfile_cutoff_trace_bound
#print axioms capProfile_R42_trace_bound_of_cutoffs
#print axioms abs_rellichCutoffError_le
#print axioms abs_rellichVolumeDensity_weighted_integral_le
#print axioms tendsto_rellichCutoffError_of_seam_energy

end
end ABG4.Periodic
