module

public import ABG4.RellichR42PeriodicWeight
public import ABG4.RellichR42MarkedCap

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalEntropyNear ABG4.ReflectedKernel ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Real Topology

noncomputable section

private theorem r42_scaledPhase_horizontalPoint (p : Phase) :
    scaledPhase (rellichHorizontalPoint p) = r42ScaledHorizontalPhase p := by
  rw [rellichHorizontalPoint_apply]
  rfl

private theorem r42_scaledHorizontalPhase_eq (p : Phase) :
    r42ScaledHorizontalPhase p = horizontalPhase (epsilon⁻¹ • p) := by
  unfold r42ScaledHorizontalPhase horizontalPhase
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv] <;> ring

private theorem r42_horizontalPhase_contDiff : ContDiff ℝ 1 horizontalPhase := by
  unfold horizontalPhase
  fun_prop

/-- The tapered root on the strict core has the same graph Jacobian as
the periodic root in the orthonormal period representative. -/
theorem r42_core_model_jacobian {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : ContDiff ℝ 1 T) {p : Phase}
    (hx : |p.1| < core) (hy : |p.2| < core) :
    rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint) p =
      physicalGraphJacobian T (epsilon⁻¹ • p) := by
  let F := T ∘ horizontalPhase
  let L : Phase →L[ℝ] Phase := epsilon⁻¹ • ContinuousLinearMap.id ℝ Phase
  let q := epsilon⁻¹ • p
  let R := taperRoot d ∘ rellichHorizontalPoint
  have hf := ((hT.comp r42_horizontalPhase_contDiff).differentiable (by norm_num) q).hasFDerivAt
  have hA : ∀ᶠ v : Phase in 𝓝 p, |v.1| < core :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const hx
  have hB : ∀ᶠ v : Phase in 𝓝 p, |v.2| < core :=
    continuous_snd.abs.continuousAt.eventually_lt continuousAt_const hy
  have he : R =ᶠ[𝓝 p] (fun v : Phase ↦ epsilon*(F (L v)-2)) := by
    filter_upwards [hA,hB] with v hv₁ hv₂
    change taperRoot d (rellichHorizontalPoint v) = _
    rw [taperRoot_core d (show |(rellichHorizontalPoint v) 0| ≤ core from hv₁.le)
      (show |(rellichHorizontalPoint v) 1| ≤ core from hv₂.le), lowerRoot,
      r42_scaledPhase_horizontalPoint, r42_scaledHorizontalPhase_eq]
    rfl
  have hh := ((hf.comp p L.hasFDerivAt).sub_const 2).const_mul epsilon
  have hFder : HasFDerivAt (fun v : Phase ↦ epsilon*(F (L v)-2)) (fderiv ℝ F q) p := by
    convert hh using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ F q v = epsilon * (fderiv ℝ F q) (epsilon⁻¹ • v)
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ epsilon_pos.ne', one_mul]
  unfold rellichGraphJacobian rellichSlopeSq physicalGraphJacobian
  rw [he.fderiv_eq, hFder.fderiv]
  congr 1
  ring

private theorem r42_core_model_density_identity
    {U : Space → ℝ} {T : Phase → ℝ}
    (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hV : ∀ q, (1/8:ℝ) ≤ vertical q (T q)) {p : Phase}
    (hx : |p.1| < core) (hy : |p.2| < core)
    (hA : 0 < r42PhaseAlphaOf U p) :
    let a := r42PhaseAlphaOf U p
    let q := r42ScaledHorizontalPhase p
    let j := rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint) p
    let m := ‖r42ModelFluxVectorOf U d p‖
    j*m = a*r42PhaseMass T q ∧
      j*fluxEntropy m = a*phaseEntropyDensity T q+(a*Real.log a)*r42PhaseMass T q := by
  let a := r42PhaseAlphaOf U p
  let q := r42ScaledHorizontalPhase p
  let j := rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint) p
  let m := ‖r42ModelFluxVectorOf U d p‖
  let u := √(Q q (T q))
  let v := vertical q (T q)
  let x := epsilon⁻¹ • p
  have hv : 0 < v := (by norm_num : (0:ℝ) < 1/8).trans_le (hV q)
  have hq : horizontalPhase x = q := (r42_scaledHorizontalPhase_eq p).symm
  have hm : m = a*u := by
    change ‖r42ModelFluxVectorOf U d p‖ = _
    rw [r42_smooth_core_model_norm_eq_of_old d
      (show |(rellichHorizontalPoint p) 0| < core from hx)
      (show |(rellichHorizontalPoint p) 1| < core from hy)]
    change |a| * √(Q (scaledPhase (rellichHorizontalPoint p))
      (T (scaledPhase (rellichHorizontalPoint p)))) = a*u
    rw [abs_of_pos hA, r42_scaledPhase_horizontalPoint]
  have hX : phase (physicalGraphPoint T x) = q := by
    rw [phase_eq_horizontalPhase]
    exact hq
  have hZ : physicalGraphPoint T x 2 = T q := by
    change T (horizontalPhase x) = T q
    rw [hq]
  have hGradient : ‖gradient physicalG (physicalGraphPoint T x)‖ = u := by
    have hQ := Q_eq_physical_gradient (physicalGraphPoint T x)
    rw [hX,hZ] at hQ
    rw [show u = √(Q q (T q)) from rfl,hQ,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hj : j = u/v := by
    rw [show j = physicalGraphJacobian T x from r42_core_model_jacobian d hT hx hy,
      physicalGraphJacobian_eq hT d.root x (hq ▸ hv),hGradient,hq]
  have hf : u^2 = Q q (T q) := Real.sq_sqrt (Q_pos hv).le
  have hu : 0 < u := Real.sqrt_pos.2 (Q_pos hv)
  change j*m = a*r42PhaseMass T q ∧
      j*fluxEntropy m = a*phaseEntropyDensity T q+(a*Real.log a)*r42PhaseMass T q
  have hm' : j*m = a*r42PhaseMass T q := by
    rw [hj,hm]
    change (u/v)*(a*u) = a*(Q q (T q)/v)
    rw [← hf]
    ring
  refine ⟨hm',?_⟩
  unfold phaseEntropyDensity fluxEntropy
  rw [← mul_assoc, hm', show Real.log m = Real.log a+Real.log u from by
    rw [hm, Real.log_mul hA.ne' hu.ne']]
  change a * r42PhaseMass T q * (Real.log a + Real.log u) =
    a * (r42PhaseMass T q * Real.log u) + a * Real.log a * r42PhaseMass T q
  ring

private theorem r42_physical_core_strict {p : Phase} (hp : p ∈ r42PeriodCoreSquare) :
    |p.1| < core ∧ |p.2| < core := by
  have hd : (Certificate.d:ℝ) < core := by norm_num [core,Certificate.d,Certificate.a,Certificate.w]
  exact ⟨(abs_le.mpr hp.1).trans_lt hd,(abs_le.mpr hp.2).trans_lt hd⟩

/-- Weighted period estimates, with integrability for the literal old
weights and the model on the original projected core. -/
theorem r42_weighted_core_period_budget_of_weights {U : Space → ℝ}
    (hPhaseWeights : R42PhaseWeights U)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ)) :
    let a := r42PhaseAlphaOf U
    let j := rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint)
    let m := fun p ↦ ‖r42ModelFluxVectorOf U d p‖
    let S := r42PeriodCoreSquare
    IntegrableOn a S ∧ IntegrableOn (fluxEntropy ∘ a) S ∧
      IntegrableOn (fun p ↦ j p*m p) S ∧ IntegrableOn (fun p ↦ j p*fluxEntropy (m p)) S ∧
        |(∫ p in S, j p*m p) - (∫ p in S, a p)| ≤ (Certificate.P:ℝ) ∧
      (∫ p in S, j p*fluxEntropy (m p)) - (∫ p in S, fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in S, a p)+(Certificate.P:ℝ) := by
  let a := r42PhaseAlphaOf U
  let j := rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint)
  let m := fun p ↦ ‖r42ModelFluxVectorOf U d p‖
  let S := r42PeriodCoreSquare
  let F := r42PhaseMass T ∘ r42ScaledHorizontalPhase
  let E := phaseEntropyDensity T ∘ r42ScaledHorizontalPhase
  obtain ⟨A,B,hAc,hBc,hWeights⟩ := hPhaseWeights
  have hAamp (p : Phase) (hp : p ∈ S) : |A p| ≤ (2:ℝ)^12 := by
    have h := (hWeights p hp).2.2.1
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/16).trans h.1)]
    exact h.2.trans (by norm_num)
  have ⟨hMF,hEF⟩ := r42_weighted_actual_wave_errors d hT hTper hV hAc hAamp
    (fun p hp ↦ (hWeights p hp).2.2.2.2.1)
  have ⟨hBF,_⟩ := r42_weighted_actual_wave_errors d hT hTper hV hBc
    (fun p hp ↦ (hWeights p hp).2.2.2.1) (fun p hp ↦ (hWeights p hp).2.2.2.2.2)
  have hIds (p : Phase) (hp : p ∈ S) :
      j p*m p = A p*F p ∧ j p*fluxEntropy (m p) = A p*E p+B p*F p := by
    obtain ⟨hx,hy⟩ := r42_physical_core_strict hp
    obtain ⟨ha,hb,haI,_,_,_⟩ := hWeights p hp
    have hpos : 0 < a p := by
      change 0 < r42PhaseAlphaOf U p
      rw [← ha]
      exact (by norm_num : (0:ℝ) < 1/16).trans_le haI.1
    have h := r42_core_model_density_identity d hT hV hx hy hpos
    change j p*m p = a p*F p ∧ j p*fluxEntropy (m p) =
      a p*E p+(a p*Real.log (a p))*F p at h
    simpa only [ha, hb] using h
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hAc' : IntegrableOn A S := hAc.continuous.continuousOn.integrableOn_compact hK
  have hBc' : IntegrableOn B S := hBc.continuous.continuousOn.integrableOn_compact hK
  have hFc : Continuous F :=
    (r42_phaseMass_continuous hT.continuous hV).comp r42_scaledHorizontalPhase_continuous
  have hEc : Continuous E :=
    (r42_phaseEntropyDensity_continuous hT.continuous hV).comp r42_scaledHorizontalPhase_continuous
  have hAF : IntegrableOn (fun p ↦ A p*F p) S :=
    (hAc.continuous.mul hFc).continuousOn.integrableOn_compact hK
  have hAE : IntegrableOn (fun p ↦ A p*E p) S :=
    (hAc.continuous.mul hEc).continuousOn.integrableOn_compact hK
  have hBF' : IntegrableOn (fun p ↦ B p*F p) S :=
    (hBc.continuous.mul hFc).continuousOn.integrableOn_compact hK
  have hM' : (∫ p in S,j p*m p) = ∫ p in S,A p*F p :=
    setIntegral_congr_fun hS (fun p hp ↦ (hIds p hp).1)
  have hE' : (∫ p in S,j p*fluxEntropy (m p)) =
      (∫ p in S,A p*E p)+(∫ p in S,B p*F p) :=
    (setIntegral_congr_fun hS (fun p hp ↦ (hIds p hp).2)).trans (integral_add hAE hBF')
  have hA' : (∫ p in S,a p) = ∫ p in S,A p :=
    setIntegral_congr_fun hS (fun p hp ↦ (hWeights p hp).1.symm)
  have hB' : (∫ p in S,fluxEntropy (a p)) = ∫ p in S,B p := by
    apply setIntegral_congr_fun hS
    intro p hp
    change a p * Real.log (a p) = B p
    rw [(hWeights p hp).2.1,(hWeights p hp).1]
  have hIA : 0 ≤ (∫ p in S, A p) :=
    setIntegral_nonneg hS fun p hp ↦ (by norm_num : (0:ℝ) ≤ 1/16).trans (hWeights p hp).2.2.1.1
  have hMean' := mul_le_mul_of_nonneg_right hMean hIA
  have hMF' : |(∫ p in S,A p*F p) - ∫ p in S,A p| ≤ (Certificate.P:ℝ)/2 := by
    rw [← integral_sub hAF hAc']
    simpa only [F,Function.comp_apply,S,r42PeriodCoreSquare,mul_sub,mul_one] using hMF
  have hBF₁ : (∫ p in S,B p*F p) - ∫ p in S,B p ≤ (Certificate.P:ℝ)/2 := by
    refine (le_abs_self _).trans ?_
    rw [← integral_sub hBF' hBc']
    simpa only [F,Function.comp_apply,S,r42PeriodCoreSquare,mul_sub,mul_one] using hBF
  have hEF' : (∫ p in S,A p*E p) - periodMean T*(∫ p in S,A p) ≤ (Certificate.P:ℝ)/2 := by
    refine (le_abs_self _).trans ?_
    rw [← integral_const_mul, ← integral_sub hAE (hAc'.const_mul _)]
    have he : (fun p ↦ A p*E p-periodMean T*A p) =
        fun p ↦ A p*(E p-periodMean T) := by
      funext p
      ring
    rw [he]
    exact hEF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (integrableOn_congr_fun (fun p hp ↦ (hWeights p hp).1.symm) hS).mpr hAc'
  · refine (integrableOn_congr_fun ?_ hS).mpr hBc'
    intro p hp
    change a p * Real.log (a p) = B p
    rw [(hWeights p hp).2.1,(hWeights p hp).1]
  · exact (integrableOn_congr_fun (fun p hp ↦ (hIds p hp).1) hS).mpr hAF
  · exact (integrableOn_congr_fun (fun p hp ↦ (hIds p hp).2) hS).mpr (hAE.add hBF')
  · change |(∫ p in S,j p*m p)-(∫ p in S,a p)| ≤ _
    rw [hM',hA']
    exact hMF'.trans (by norm_num [Certificate.P,Certificate.eps])
  · change (∫ p in S,j p*fluxEntropy (m p))-(∫ p in S,fluxEntropy (a p)) ≤ _
    rw [hE',hB',hA']
    linarith only [hEF',hBF₁,hMean']

/-- The exact R42 periodic mass and signed entropy comparison on the
literal centered projected core. The old term is the actual normalized
Brownian plate flux, and the model uses the actual tapered root. -/
theorem r42_actual_weighted_core_period_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ)) :
    let a := r42OldPhaseAlpha D o t lam
    let j := rellichGraphJacobian (taperRoot d ∘ rellichHorizontalPoint)
    let m := fun p ↦ ‖r42ModelFluxVector D o t lam d p‖
    let S := r42PeriodCoreSquare
    |(∫ p in S, j p*m p) - (∫ p in S, a p)| ≤ (Certificate.P:ℝ) ∧
      (∫ p in S, j p*fluxEntropy (m p)) - (∫ p in S, fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in S, a p)+(Certificate.P:ℝ) := by
  exact (r42_weighted_core_period_budget_of_weights (U := r42OddOld D o t lam)
    (r42_old_phase_weights_on_core hD hUpper hLower hCont ht hlam hOldGeometry hRight)
    d hT hTper hV hMean).2.2.2.2

#print axioms r42_actual_weighted_core_period_budget
#print axioms r42_weighted_core_period_budget_of_weights

/-- The marked cap translates onto the literal centered projected core.
This is an exact set identity, including the four sides. -/
theorem r42MarkedCore_translation :
    (r42MarkedShift + ·) '' r42MarkedCore = r42PeriodCoreSquare := by
  have he : r42PeriodCoreSquare = rellichHorizontalPoint ⁻¹' ABG4.PhysicalEdgeStrip.projectedCore := by
    ext p
    rfl
  rw [he]
  have hx : r42MarkedCore =
      (r42MarkedShift + ·) ⁻¹' (rellichHorizontalPoint ⁻¹' ABG4.PhysicalEdgeStrip.projectedCore) :=
    rfl
  rw [hx, Set.image_preimage_eq _ (add_left_surjective r42MarkedShift)]

/-- Transport the weights and model from the centered square to the
actual marked projected core. -/
theorem r42_markedCore_weighted_period_budget_of_weights {U : Space → ℝ}
    (hPhaseWeights : R42PhaseWeights U)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ)) :
    let s := r42MarkedShift
    let a := fun p ↦ r42PhaseAlphaOf U (s+p)
    let j := rellichGraphJacobian (fun p ↦ taperRoot d (rellichHorizontalPoint (s+p)))
    let m := fun p ↦ ‖r42ModelFluxVectorOf U d (s+p)‖
    let S := r42MarkedCore
    IntegrableOn a S ∧ IntegrableOn (fluxEntropy ∘ a) S ∧
      IntegrableOn (fun p ↦ j p*m p) S ∧ IntegrableOn (fun p ↦ j p*fluxEntropy (m p)) S ∧
        |(∫ p in S, j p*m p)-(∫ p in S,a p)| ≤ (Certificate.P:ℝ) ∧
      (∫ p in S,j p*fluxEntropy (m p))-(∫ p in S,fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in S,a p)+(Certificate.P:ℝ) := by
  let s := r42MarkedShift
  let R := taperRoot d ∘ rellichHorizontalPoint
  let J := rellichGraphJacobian R
  let M := fun p ↦ ‖r42ModelFluxVectorOf U d p‖
  let A := r42PhaseAlphaOf U
  have hJ (p : Phase) :
      rellichGraphJacobian (fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))) p = J (s+p) := by
    change rellichGraphJacobian (fun p ↦ R (s+p)) p = rellichGraphJacobian R (s+p)
    simp only [rellichGraphJacobian,rellichSlopeSq,fderiv_comp_add_left]
  have hPres (f : Phase → ℝ) :
      (∫ p in r42PeriodCoreSquare,f p) = ∫ p in r42MarkedCore,f (s+p) := by
    rw [← r42MarkedCore_translation]
    exact (measurePreserving_r42_phaseShift s).setIntegral_image_emb
      (measurableEmbedding_addLeft s) f r42MarkedCore
  have hMap := (measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) r42MarkedCore
  have hIntegrable (f : Phase → ℝ) (hf : IntegrableOn f r42PeriodCoreSquare) :
      IntegrableOn (fun p ↦ f (s+p)) r42MarkedCore := by
    have hf' : IntegrableOn f ((s + ·) '' r42MarkedCore) := by
      rw [r42MarkedCore_translation]
      exact hf
    exact (hMap.integrable_comp_emb (measurableEmbedding_addLeft s)).mpr hf'
  obtain ⟨hA, hAE, hM, hE, hBud⟩ := r42_weighted_core_period_budget_of_weights
    hPhaseWeights d hT hTper hV hMean
  refine ⟨hIntegrable _ hA, hIntegrable _ hAE, ?_, ?_, ?_⟩
  · change IntegrableOn (fun p ↦
      rellichGraphJacobian (fun q ↦ taperRoot d (rellichHorizontalPoint (s+q))) p *
        M (s+p)) r42MarkedCore
    simp_rw [hJ]
    exact hIntegrable _ hM
  · change IntegrableOn (fun p ↦
      rellichGraphJacobian (fun q ↦ taperRoot d (rellichHorizontalPoint (s+q))) p *
        fluxEntropy (M (s+p))) r42MarkedCore
    simp_rw [hJ]
    exact hIntegrable _ hE
  · change |(∫ p in r42PeriodCoreSquare,J p*M p)-(∫ p in r42PeriodCoreSquare,A p)| ≤
      (Certificate.P:ℝ) ∧
      (∫ p in r42PeriodCoreSquare,J p*fluxEntropy (M p))-(∫ p in r42PeriodCoreSquare,fluxEntropy (A p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in r42PeriodCoreSquare,A p)+(Certificate.P:ℝ) at hBud
    rw [hPres (fun p ↦ J p*M p),hPres A,hPres (fun p ↦ J p*fluxEntropy (M p)),
      hPres (fun p ↦ fluxEntropy (A p))] at hBud
    change |(∫ p in r42MarkedCore,
      rellichGraphJacobian (fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))) p*M (s+p))-
        (∫ p in r42MarkedCore,A (s+p))| ≤ (Certificate.P:ℝ) ∧
      (∫ p in r42MarkedCore,
        rellichGraphJacobian (fun p ↦ taperRoot d (rellichHorizontalPoint (s+p))) p*
          fluxEntropy (M (s+p)))-(∫ p in r42MarkedCore,fluxEntropy (A (s+p))) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in r42MarkedCore,A (s+p))+(Certificate.P:ℝ)
    simp_rw [hJ]
    exact hBud

/-- Translate periodic model and old plate integrals without changing their
normalization, so the comparison feeds the actual marked Rellich core. -/
theorem r42_markedCore_weighted_period_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : ContDiff ℝ 1 T)
    (hTper : PeriodicPropagation.PhasePeriodic T)
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    (hMean : periodMean T ≤ -(Certificate.periodGain:ℝ)) :
    let s := r42MarkedShift
    let a := fun p ↦ r42OldPhaseAlpha D o t lam (s+p)
    let j := rellichGraphJacobian (fun p ↦ taperRoot d (rellichHorizontalPoint (s+p)))
    let m := fun p ↦ ‖r42ModelFluxVector D o t lam d (s+p)‖
    let S := r42MarkedCore
    |(∫ p in S, j p*m p)-(∫ p in S,a p)| ≤ (Certificate.P:ℝ) ∧
      (∫ p in S,j p*fluxEntropy (m p))-(∫ p in S,fluxEntropy (a p)) ≤
        -(Certificate.periodGain:ℝ)*(∫ p in S,a p)+(Certificate.P:ℝ) := by
  exact (r42_markedCore_weighted_period_budget_of_weights (U := r42OddOld D o t lam)
    (r42_old_phase_weights_on_core hD hUpper hLower hCont ht hlam hOldGeometry hRight)
    d hT hTper hV hMean).2.2.2.2

#print axioms r42_markedCore_weighted_period_budget
#print axioms r42_markedCore_weighted_period_budget_of_weights

#print axioms r42_core_model_jacobian

end
end ABG4.Periodic
