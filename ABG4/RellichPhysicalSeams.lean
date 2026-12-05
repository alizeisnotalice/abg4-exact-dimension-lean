module

public import ABG4.RellichPhysicalCutoff
public import ABG4.RellichTraceIdentification
public import ABG4.RellichSeamCutoff
public import ABG4.RellichCapOneSided
public import ABG4.RellichClosedSeamCutoff

/-!
# Physical seam cutoffs in Cartesian graph integration
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff Gradient Topology
open ABG4.PhysicalStage ABG4.Rellich

noncomputable section

theorem rellichCartesianPoint_cartCoordinates (x : Space) :
    rellichCartesianPoint (cartCoordinates x) = x := by
  ext i
  fin_cases i <;> rfl

theorem contDiff_rellichCartesianPoint : ContDiff ℝ ∞ rellichCartesianPoint := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have h : ContDiff ℝ ∞ (fun w : Phase × ℝ ↦ (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact E.contDiff.comp h

/-- The Cartesian coordinates as a homeomorphism with the explicit
physical inverse. -/
def rellichCartesianChart : Space ≃ₜ Phase × ℝ where
  toFun := cartCoordinates
  invFun := rellichCartesianPoint
  left_inv := rellichCartesianPoint_cartCoordinates
  right_inv := cartCoordinates_rellichCartesianPoint
  continuous_toFun := cartCoordinates.continuous
  continuous_invFun := contDiff_rellichCartesianPoint.continuous

private theorem sqrt_cartGradSq_physical_comp {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (w : Phase × ℝ) :
    Real.sqrt (cartGradSq (f ∘ rellichCartesianPoint) w) = ‖∇ f (rellichCartesianPoint w)‖ := by
  have hfd : Differentiable ℝ (f ∘ rellichCartesianPoint) :=
    (hf.comp (contDiff_rellichCartesianPoint.of_le (by simp))).differentiable one_ne_zero
  have hc : (f ∘ rellichCartesianPoint) ∘ cartCoordinates = f := by
    funext x
    simp only [Function.comp_apply,rellichCartesianPoint_cartCoordinates]
  rw [← cartCoordinates_rellichCartesianPoint w, cartGradSq_eq_norm_gradient hfd, hc,
    cartCoordinates_rellichCartesianPoint, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- A radius-scaled volume energy estimate controls any physical
cutoff with its gradient supported in the stated collar. -/
theorem tendsto_physical_cutoff_energy_of_leakage {H : Phase → ℝ} (hH : Continuous H)
    (L M : ℝ) {v ψ : Phase × ℝ → ℝ}
    (hψ : Continuous ψ)
    (hψbd : ∀ w ∈ rellichGraphCap H L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hEnergy : IntegrableOn (cartGradSq v) (rellichGraphCap H L M))
    (η : ℕ → Space → ℝ) (hχA : ∀ j, ContDiff ℝ 1 (η j))
    (T : ℕ → Set Space) (hT : ∀ j, MeasurableSet (T j))
    {δ : ℕ → ℝ} {C : ℝ}
    (hCbd : ∀ j x, ‖∇ (η j) x‖ ≤ C / δ j)
    (hZero : ∀ j x, x ∉ T j → ∇ (η j) x = 0)
    (hLeak : Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
      rellichCartesianPoint ⁻¹' T j, cartGradSq v w) / δ j) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
      |ψ w| * Real.sqrt (cartGradSq (η j ∘ rellichCartesianPoint) w) * cartGradSq v w)
      atTop (𝓝 0) := by
  let cap := rellichGraphCap H L M
  let μ : Measure (Phase × ℝ) := volume.restrict cap
  let D (j : ℕ) := rellichCartesianPoint ⁻¹' T j
  let χ (j : ℕ) := η j ∘ rellichCartesianPoint
  have hχ (j : ℕ) : ContDiff ℝ 1 (χ j) :=
    (hχA j).comp (contDiff_rellichCartesianPoint.of_le (by simp))
  have hcM := (isCompact_rellichGraphCap hH L M).measurableSet
  have hD (j : ℕ) : MeasurableSet (D j) :=
    (hT j).preimage contDiff_rellichCartesianPoint.continuous.measurable
  let e (j : ℕ) := fun w ↦ |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq v w
  have hUp (j : ℕ) : ∀ᵐ w ∂μ, e j w ≤ (D j).indicator (fun w ↦ C / δ j * cartGradSq v w) w := by
    filter_upwards [ae_restrict_mem (μ := volume) hcM] with w hw
    have hQ : 0 ≤ cartGradSq v w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hRoot := sqrt_cartGradSq_physical_comp (hχA j) w
    by_cases hm : w ∈ D j
    · rw [indicator_of_mem hm]
      unfold e
      rw [show √(cartGradSq (χ j) w) = _ from hRoot, abs_of_nonneg (hψbd w hw).1]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) (hψbd w hw).2).trans (hCbd j _)) hQ
    · rw [indicator_of_notMem hm]
      unfold e
      rw [show √(cartGradSq (χ j) w) = _ from hRoot,
        hZero j _ hm, norm_zero, mul_zero, zero_mul]
  have hPos (j : ℕ) : ∀ᵐ w ∂μ, 0 ≤ e j w := ae_of_all _ fun w ↦ by
    simp only [e,cartGradSq]
    positivity
  have hBd (j : ℕ) : (∫ w, e j w ∂μ) ≤
      C * (∫ w in cap ∩ D j, cartGradSq v w) / δ j := by
    have heMeas : AEStronglyMeasurable (e j) μ := by
      have hχ' : ContDiff ℝ (0+1) (χ j) := (hχ j).of_le (by norm_num)
      exact ((hψ.abs.mul (Real.continuous_sqrt.comp
        (cartGradSq_contDiff hχ').continuous)).aestronglyMeasurable).mul hEnergy.aestronglyMeasurable
    have hi := (hEnergy.const_mul (C / δ j)).indicator (hD j)
    have heI := hi.mono_nonneg heMeas (hPos j) (hUp j)
    calc
      _ ≤ ∫ w, (D j).indicator (fun w ↦ C / δ j * cartGradSq v w) w ∂μ :=
        integral_mono_ae heI hi (hUp j)
      _ = _ := by
        rw [integral_indicator (hD j), Measure.restrict_restrict (hD j), inter_comm,
          integral_const_mul]
        ring
  have hup := hLeak.const_mul C
  simp only [mul_zero] at hup
  exact squeeze_zero (fun j ↦ integral_nonneg_of_ae (hPos j))
    (fun j ↦ by simpa only [mul_div_assoc] using hBd j) hup

/-- These physical seam cutoffs supply the regularity and error hypotheses
of the fixed-cap Rellich theorem. The quantitative input is the unweighted
collar energy divided by its radius, measured on the original cap. -/
theorem exists_physical_seam_cutoffs {ι : Type*} [Fintype ι]
    (seam : ι → AffineSeam Space) {H : Phase → ℝ} (hH : Continuous H)
    (L M : ℝ) {v ψ : Phase × ℝ → ℝ}
    (hψ : Continuous ψ)
    (hψbd : ∀ w ∈ rellichGraphCap H L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hEnergy : IntegrableOn (cartGradSq v) (rellichGraphCap H L M))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hLocal : ∀ w ∈ rellichGraphCap H L M,
      (∀ i, rellichCartesianPoint w ∉ (seam i).carrier) →
        ∃ g : Phase × ℝ → ℝ, ContDiffAt ℝ 2 g w ∧
          g =ᶠ[𝓝[rellichGraphCap H L M] w] v)
    (hOff : ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
      ∀ i, rellichCartesianPoint (p,H p) ∉ (seam i).carrier)
    (hLeak : Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
      rellichCartesianPoint ⁻¹' affineSeamCollars seam (δ j), cartGradSq v w) / δ j)
      atTop (𝓝 0)) :
    ∃ χ : ℕ → Phase × ℝ → ℝ,
      (∀ j, ContDiff ℝ 1 (χ j)) ∧
      (∀ j w, 0 ≤ χ j w ∧ χ j w ≤ 1) ∧
      (∀ j w, w ∈ rellichGraphCap H L M ∩ tsupport (χ j) → ∃ g : Phase × ℝ → ℝ,
        ContDiffAt ℝ 2 g w ∧ g =ᶠ[𝓝[rellichGraphCap H L M] w] v) ∧
      (∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        ∀ᶠ j in atTop, χ j (p,H p) = 1) ∧
      Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
        |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq v w) atTop (𝓝 0) := by
  let cap := rellichGraphCap H L M
  let χ (j : ℕ) := affineSeamCutoff seam (δ j) ∘ rellichCartesianPoint
  have hχA (j : ℕ) : ContDiff ℝ 1 (affineSeamCutoff seam (δ j)) :=
    contDiff_affineSeamCutoff seam (δ j) 1
  have hχ (j : ℕ) : ContDiff ℝ 1 (χ j) :=
    (hχA j).comp (contDiff_rellichCartesianPoint.of_le (by simp))
  have hLocal' (j : ℕ) (w : Phase × ℝ) (hw : w ∈ cap ∩ tsupport (χ j)) :
      ∃ g : Phase × ℝ → ℝ, ContDiffAt ℝ 2 g w ∧ g =ᶠ[𝓝[cap] w] v := by
    apply hLocal w hw.1
    intro i hi
    have hd : (seam i).distance (rellichCartesianPoint w) = 0 := by
      simp only [AffineSeam.distance_eq_infDist, Metric.infDist_zero_of_mem hi]
    have hc : Continuous (fun y ↦ (seam i).distance (rellichCartesianPoint y)) :=
      (seam i).lipschitzWith_distance.continuous.comp contDiff_rellichCartesianPoint.continuous
    have he := hc.continuousAt.eventually_lt tendsto_const_nhds
      (show (seam i).distance (rellichCartesianPoint w) < δ j by rw [hd]; exact hδ₀ j)
    exact (notMem_tsupport_iff_eventuallyEq.mpr <| he.mono fun _ hy ↦
      affineSeamCutoff_zero seam (hδ₀ j) ⟨i, hy.le⟩) hw.2
  have hOff' : ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
      ∀ᶠ j in atTop, χ j (p,H p) = 1 :=
    hOff.mono fun p hp ↦ affineSeamCutoff_eventually_one seam hδ (Eventually.of_forall hδ₀) hp
  obtain ⟨C,hC,hCbd⟩ := exists_gradient_affineSeamCutoff_bound seam
  refine ⟨χ,hχ,fun j w ↦ affineSeamCutoff_mem_Icc seam (δ j) _,hLocal',hOff',?_⟩
  exact tendsto_physical_cutoff_energy_of_leakage hH L M hψ hψbd hEnergy
    (fun j ↦ affineSeamCutoff seam (δ j)) hχA (fun j ↦ affineSeamCollars seam (δ j))
    (fun j ↦ (isClosed_affineSeamCollars seam (δ j)).measurableSet)
    (fun j w ↦ hCbd _ (hδ₀ j) w)
    (fun j _ ↦ gradient_affineSeamCutoff_zero_off_collars seam (hδ₀ j)) hLeak

/-- The R42 numerical coefficient applies to the physical one-sided trace
on a finite affine cap once the unweighted collar energy is little-o of
its radius. Local smooth extensions, the original volume budgets, and the
tangential trace bound are the only other analytic inputs. -/
theorem capProfile_R42_trace_bound_of_collar_leakage {ι : Type*} [Fintype ι]
    (seam : ι → AffineSeam Space) (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {L M U₁ W F : ℝ} {v ψ : Phase × ℝ → ℝ} {g : Phase → ℝ}
    (hL : 0 ≤ L) (hM : 0 < M) (hψ : ContDiff ℝ 1 ψ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hBdry : EqOn (rellichGraphTrace (P.height ∘ rellichHorizontalPoint) v) g (rellichSquare L))
    (hTrace : ∀ᵐ p ∂volume.restrict (rellichSquare L), rellichSlopeSq g p ≤ U₁^2)
    (hWi : IntegrableOn (cartGradSq v) (rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M))
    (hFi : IntegrableOn (fun w ↦ (cartLaplacian v w)^2)
      (rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ))
    (hWb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq v w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian v w)^2) ≤ F^2)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hLocal : let cap := rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M
      ∀ w ∈ cap, (∀ i, rellichCartesianPoint w ∉ (seam i).carrier) →
        ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧ V =ᶠ[𝓝[cap] w] v)
    (hOff : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        ∀ i, rellichCartesianPoint (p,H p) ∉ (seam i).carrier)
    (hLeak : let H := P.height ∘ rellichHorizontalPoint
      Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
        rellichCartesianPoint ⁻¹' affineSeamCollars seam (δ j), cartGradSq v w) / δ j)
        atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M) v (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
  have hH := P.continuous_height.comp rellichHorizontalPoint.continuous
  obtain ⟨χ,hχ,hχbd,hLocal',hlim,hSeam⟩ :=
    exists_physical_seam_cutoffs seam hH L M hψ.continuous hψBounds
      hWi hδ hδ₀ hLocal hOff hLeak
  have hTop (p : Phase) (_ : p ∈ rellichSquare L) :
      (P.height ∘ rellichHorizontalPoint) p ≤ M := (P.height_nonpos _).trans hM.le
  have hlim' : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        Tendsto (fun j ↦ χ j (p,H p)) atTop (𝓝 1) :=
    hlim.mono fun p hp ↦ tendsto_const_nhds.congr' (hp.mono fun _ hj ↦ hj.symm)
  exact capProfile_R42_trace_bound_of_local_extensions P hLip φ hφ hL hψ hW hF hTop
    hψTop hψx hψy hψBounds hψGrad hArea hBdry hTrace
    (hWi.mono_set inter_subset_left) hFi hWb hFb χ hχ (fun j w _ ↦ hχbd j w)
    hLocal' (ae_uniqueDiffWithinAt_capProfile_traceWindow P hLip hM ψ) hlim' hSeam

/-- Smooth physical cutoffs around a closed seam set itself. The leakage
input is measured only where the actual distance to that set is at most
four times the cutoff radius. -/
theorem exists_closed_physical_seam_cutoffs
    (S : Set Space) (hS : IsClosed S) {H : Phase → ℝ} (hH : Continuous H)
    (L M : ℝ) {v ψ : Phase × ℝ → ℝ}
    (hψ : Continuous ψ)
    (hψbd : ∀ w ∈ rellichGraphCap H L M, 0 ≤ ψ w ∧ ψ w ≤ 1)
    (hEnergy : IntegrableOn (cartGradSq v) (rellichGraphCap H L M))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ j, 0 < δ j)
    (hLocal : ∀ w ∈ rellichGraphCap H L M,
      rellichCartesianPoint w ∉ S →
        ∃ g : Phase × ℝ → ℝ, ContDiffAt ℝ 2 g w ∧
          g =ᶠ[𝓝[rellichGraphCap H L M] w] v)
    (hOff : ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
      rellichCartesianPoint (p,H p) ∉ S)
    (hLeak : S.Nonempty → Tendsto (fun j ↦ (∫ w in rellichGraphCap H L M ∩
      {w | Metric.infDist (rellichCartesianPoint w) S ≤ 4 * δ j}, cartGradSq v w) / δ j)
      atTop (𝓝 0)) :
    ∃ χ : ℕ → Phase × ℝ → ℝ,
      (∀ j, ContDiff ℝ 1 (χ j)) ∧
      (∀ j w, 0 ≤ χ j w ∧ χ j w ≤ 1) ∧
      (∀ j w, w ∈ rellichGraphCap H L M ∩ tsupport (χ j) → ∃ g : Phase × ℝ → ℝ,
        ContDiffAt ℝ 2 g w ∧ g =ᶠ[𝓝[rellichGraphCap H L M] w] v) ∧
      (∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        ∀ᶠ j in atTop, χ j (p,H p) = 1) ∧
      Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
        |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq v w) atTop (𝓝 0) := by
  by_cases hNonempty : S.Nonempty
  · let η (j : ℕ) := closedSeamCutoff S (hδ₀ j)
    let χ (j : ℕ) := η j ∘ rellichCartesianPoint
    let T (j : ℕ) := {x : Space | Metric.infDist x S ≤ 4 * δ j}
    have hη (j : ℕ) : ContDiff ℝ 1 (η j) := (contDiff_closedSeamCutoff S (hδ₀ j)).of_le (by simp)
    have hχ (j : ℕ) : ContDiff ℝ 1 (χ j) :=
      (hη j).comp (contDiff_rellichCartesianPoint.of_le (by simp))
    have hT (j : ℕ) : MeasurableSet (T j) := (isClosed_le
      (Metric.lipschitz_infDist_pt S).continuous continuous_const).measurableSet
    have hZero (j : ℕ) (x : Space) (hx : x ∉ T j) : ∇ (η j) x = 0 := by
      by_contra hn
      exact hx ((tsupport_gradient_closedSeamCutoff_subset S (hδ₀ j))
        (subset_tsupport _ hn)).2
    have hNear (j : ℕ) (w : Phase × ℝ) (hw : w ∈ tsupport (χ j)) :
        rellichCartesianPoint w ∉ S := by
      intro hs
      have hc := (Metric.lipschitz_infDist_pt S).continuous.comp contDiff_rellichCartesianPoint.continuous
      have hd : Metric.infDist (rellichCartesianPoint w) S < δ j := by
        rw [Metric.infDist_zero_of_mem hs]
        exact hδ₀ j
      have hN := hc.continuousAt.eventually_lt tendsto_const_nhds hd
      exact (notMem_tsupport_iff_eventuallyEq.mpr <| hN.mono fun _ hy ↦
        closedSeamCutoff_zero (hδ₀ j) hy.le) hw
    refine ⟨χ,hχ,fun j w ↦ closedSeamCutoff_mem_Icc S (hδ₀ j) _,?_,?_,?_⟩
    · exact fun j w hw ↦ hLocal w hw.1 (hNear j w hw.2)
    · exact hOff.mono fun _ hp ↦ closedSeamCutoff_eventually_one hS hNonempty hδ₀ hδ hp
    · exact tendsto_physical_cutoff_energy_of_leakage hH L M hψ hψbd hEnergy η hη T hT
        (fun j x ↦ norm_gradient_closedSeamCutoff_le S (hδ₀ j) x) hZero (hLeak hNonempty)
  · have hEmpty : S = ∅ := not_nonempty_iff_eq_empty.mp hNonempty
    refine ⟨fun _ _ ↦ 1,fun _ ↦ contDiff_const,fun _ _ ↦ by norm_num,?_,?_,?_⟩
    · exact fun _ w hw ↦ hLocal w hw.1 (by simp [hEmpty])
    · exact ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    · simp [cartGradSq,cartPartial]

#print axioms tendsto_physical_cutoff_energy_of_leakage
#print axioms exists_physical_seam_cutoffs
#print axioms capProfile_R42_trace_bound_of_collar_leakage
#print axioms exists_closed_physical_seam_cutoffs

end
end ABG4.Periodic
