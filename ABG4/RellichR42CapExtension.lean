module

public import ABG4.RellichR42TraceGlue
public import ABG4.RellichSmoothExtension

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich
open ABG4.RoundedGenerator ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

private theorem r42_cap_cartLaplacian_eq_of_germ
    {v G : Phase × ℝ → ℝ} {w : Phase × ℝ} (heq : G =ᶠ[𝓝 w] v) :
    cartLaplacian G w = cartLaplacian v w := by
  unfold cartLaplacian
  apply Finset.sum_congr rfl
  intro i _
  have hEq : cartPartial G i =ᶠ[𝓝 w] cartPartial v i :=
    (heq.fderiv (𝕜 := ℝ)).mono fun p hp ↦
      congrArg (fun A : (Phase × ℝ) →L[ℝ] ℝ ↦ A (cartAxis i)) hp
  unfold cartPartial at *
  rw [hEq.fderiv_eq]

private theorem r42Cap_cartesian_contDiff : ContDiff ℝ 2 rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have h : ContDiff ℝ 2 (fun w : Phase × ℝ ↦ (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

/-- A single global smooth comparison field agrees with the normalized
R42 comparison field on an open neighborhood of the whole closed cap.
It supplies the exact bottom value and tangential budgets, and the
forcing budget on the active portion. -/
theorem exists_r42_comparison_full_cap_extension
    {D : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hBottomRadius : ∀ p ∈ rellichSquare L,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100)
    (hBall : ∀ w ∈ rellichGraphCap ((profile d).height ∘ rellichHorizontalPoint) L M,
      rellichCartesianPoint w ∈ ball 0 (74 / 100)) (ψ : Phase × ℝ → ℝ) :
    let P := (profile d).height ∘ rellichHorizontalPoint
    ∃ O : Set (Phase × ℝ), IsOpen O ∧ rellichGraphCap P L M ⊆ O ∧
      ∃ G : Phase × ℝ → ℝ, ContDiff ℝ 2 G ∧
        EqOn G (r42ComparisonField D o t lam ∘ rellichCartesianPoint) O ∧
        (∀ p ∈ rellichSquare L, |G (p,P p)| ≤ (Certificate.U₀ : ℝ)) ∧
        (∀ᵐ p ∂volume.restrict (rellichSquare L), rellichTraceGradSq P G p ≤
          (Certificate.U₁ : ℝ)^2) ∧
        (∫ w in rellichActiveCap P L M ψ, (cartLaplacian G w)^2) ≤
          (Certificate.forcing : ℝ)^2 := by
  let P := (profile d).height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let a := rellichActiveCap P L M ψ
  let V := r42ComparisonField D o t lam ∘ rellichCartesianPoint
  let U := r42OddOld D o t lam
  have hP : Continuous P := (profile d).continuous_height.comp rellichHorizontalPoint.continuous
  have hK : IsCompact K := isCompact_rellichGraphCap hP L M
  have ha : IsCompact a := hK.inter_right (isClosed_tsupport ψ)
  have hBottom (p : Phase) (hp : p ∈ rellichSquare L) : (p,P p) ∈ K :=
    ⟨hp, le_rfl, ((profile d).height_nonpos _).trans hM⟩
  have hPlate (w : Phase × ℝ) (hw : w ∈ K) :
      ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ (47/100 : ℝ) := by
    obtain ⟨p,z⟩ := w
    have he : rellichCartesianPoint (p,z) = r42TracePoint (rellichHorizontalPoint p) z :=
      (r42TracePoint_cartesian p z).symm
    rw [he, r42TracePoint_horizontal]
    have h := r42TracePoint_norm_le_of_abs_le (x := rellichHorizontalPoint p)
      (s := 0) (z := P p) (by simp)
    rw [r42TracePoint_zero, r42TracePoint_cartesian] at h
    exact h.trans (hBottomRadius p hw.1)
  obtain ⟨hU,hU'⟩ := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  have hLocal (w : Phase × ℝ) (hw : w ∈ K) : ContDiffAt ℝ 2 V w := by
    let y := rellichCartesianPoint w
    let p := r42Plate (r42Horizontal y)
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact (hPlate w hw).trans_lt (by norm_num)
    have h₃ : ContDiffAt ℝ 3 U p :=
      ((hU' _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    have hA : ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y :=
      (((h₃.fderiv_right (m := 2) (by norm_num)).comp y
        (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const)
    have hχ : ContDiffAt ℝ 2 (cutoff ∘ r42Horizontal) y :=
      (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
    have hC : ContDiffAt ℝ 2 (r42ComparisonField D o t lam) y :=
      (hU _ (hBall w hw)).1.add ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
    exact hC.comp w r42Cap_cartesian_contDiff.contDiffAt
  obtain ⟨O,hO,hKO,G,hG,hEq⟩ := exists_contDiff_two_extension_of_localAt
    (A := univ) (v := V) hK (fun w hw ↦ ⟨V,hLocal w hw,EventuallyEq.rfl⟩)
  have hSame : EqOn G V O := by simpa only [univ_inter] using hEq
  have hGerm (w : Phase × ℝ) (hw : w ∈ K) : G =ᶠ[𝓝 w] V := by
    have hn : ∀ᶠ y in 𝓝 w, y ∈ O := hO.mem_nhds (hKO hw)
    exact hn.mono fun _ h ↦ hSame h
  refine ⟨O,hO,hKO,G,hG,hSame,?_,?_,?_⟩
  · intro p hp
    rw [hSame (hKO (hBottom p hp))]
    change |r42ComparisonField D o t lam (rellichCartesianPoint (p,P p))| ≤ _
    have he := r42TracePoint_cartesian p (P p)
    rw [← he]
    apply r42_actual_comparison_value_trace_budget hD hUpper hLower hCont ht hlam hOldGeometry
      hRight d hT hSlope hVertical
    simpa only [r42TracePoint_cartesian] using hBottomRadius p hp
  · apply ae_rellichTraceGradSq_le_of_eqOn_open hP hO hSame measurableSet_Icc
      (fun p hp ↦ hKO (hBottom p hp))
    exact r42_actual_comparison_trace_budget hD hUpper hLower hCont ht hlam hOldGeometry
      hRight d hT hSlope hVertical hRise hBottomRadius
  · calc
      _ = ∫ w in a, (cartLaplacian V w)^2 := integral_congr_ae
        (ae_restrict_of_forall_mem ha.measurableSet fun w hw ↦
          congrArg (fun z : ℝ ↦ z^2) (r42_cap_cartLaplacian_eq_of_germ (hGerm w hw.1)))
      _ ≤ _ := r42_actual_cartesian_forcing_budget hD hUpper hLower hCont ht hlam hOldGeometry
        hRight d hM hMmax ha.measurableSet inter_subset_left
        (isCompact_Icc : IsCompact (rellichSquare L)) (fun _ hw ↦ hw.1.1) hArea
        (fun w hw ↦ hPlate w hw.1) (fun w hw ↦ hBall w hw.1)

#print axioms exists_r42_comparison_full_cap_extension

end
end ABG4.Periodic
