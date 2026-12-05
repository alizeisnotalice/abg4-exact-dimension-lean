module

public import ABG4.RellichR42FullForcing
public import ABG4.RellichSmoothExtension

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open ContinuousLinearMap
open scoped ContDiff Laplacian Topology

noncomputable section

private theorem cartLaplacian_congr_at
    {G G' : Phase × ℝ → ℝ} {w : Phase × ℝ} (heq : G =ᶠ[𝓝 w] G') :
    cartLaplacian G w = cartLaplacian G' w := by
  unfold cartLaplacian
  apply Finset.sum_congr rfl
  intro i _
  have heq' : cartPartial G i =ᶠ[𝓝 w] cartPartial G' i :=
    (heq.fderiv (𝕜 := ℝ)).mono fun y hy =>
      congrArg (fun g : (Phase × ℝ) →L[ℝ] ℝ ↦ g (cartAxis i)) hy
  unfold cartPartial at *
  rw [heq'.fderiv_eq]

private theorem cartesian_contDiff : ContDiff ℝ 2 rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ 2 (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

/-- A smooth extension of the actual normalized comparator over the active
cap supplies the (hFb) input of the physical tapered Rellich estimate. -/
theorem exists_r42_actual_comparison_extension_with_forcing_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) {L M : ℝ} {ψ : Phase × ℝ → ℝ}
    (hM : 0 ≤ M) (hMmax : M + 2*epsilon ≤ 1)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hRadius : ∀ w ∈ rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ,
      ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100)
    (hBall : ∀ w ∈ rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ,
      rellichCartesianPoint w ∈ ball 0 (74 / 100)) :
    let K := rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ
    ∃ O : Set (Phase × ℝ), IsOpen O ∧ K ⊆ O ∧ ∃ G : Phase × ℝ → ℝ,
      ContDiff ℝ 2 G ∧ EqOn G (r42ComparisonField D o t lam ∘ rellichCartesianPoint) O ∧
        (∫ w in K, (cartLaplacian G w)^2) ≤ (Certificate.forcing : ℝ)^2 := by
  let K := rellichActiveCap ((profile d).height ∘ rellichHorizontalPoint) L M ψ
  let U := r42OddOld D o t lam
  let v := r42ComparisonField D o t lam ∘ rellichCartesianPoint
  have hK : IsCompact K := (isCompact_rellichGraphCap
    ((profile d).continuous_height.comp rellichHorizontalPoint.continuous) L M).inter_right
      (isClosed_tsupport ψ)
  obtain ⟨hU, hU'⟩ := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  have hLocal (w : Phase × ℝ) (hw : w ∈ K) : ContDiffAt ℝ 2 v w := by
    let y := rellichCartesianPoint w
    let p := r42Plate (r42Horizontal y)
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact (hRadius w hw).trans_lt (by norm_num)
    have h₃ : ContDiffAt ℝ 3 U p :=
      ((hU' _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    have hA : ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y :=
      (((h₃.fderiv_right (m := 2) (by norm_num)).comp y
        (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const)
    have hχ : ContDiffAt ℝ 2 (cutoff ∘ r42Horizontal) y :=
      (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
    have hC : ContDiffAt ℝ 2 (r42ComparisonField D o t lam) y :=
      (hU _ (hBall w hw)).1.add ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
    exact hC.comp w cartesian_contDiff.contDiffAt
  obtain ⟨O, hO, hKO, G, hG, hEq⟩ :=
    ABG4.Rellich.exists_contDiff_two_extension_of_localAt (A := univ) (v := v)
      hK (fun w hw ↦ ⟨v, hLocal w hw, EventuallyEq.rfl⟩)
  have hEq' : EqOn G v O := by simpa only [univ_inter] using hEq
  refine ⟨O, hO, hKO, G, hG, hEq', ?_⟩
  have hL (w : Phase × ℝ) (hw : w ∈ K) : cartLaplacian G w = cartLaplacian v w := by
    have hN : ∀ᶠ p in 𝓝 w, p ∈ O := hO.mem_nhds (hKO hw)
    exact cartLaplacian_congr_at (hN.mono fun _ hp ↦ hEq' hp)
  calc
    _ = ∫ w in K, (cartLaplacian v w)^2 := integral_congr_ae
      (ae_restrict_of_forall_mem hK.measurableSet fun w hw ↦
        congrArg (fun x : ℝ ↦ x^2) (hL w hw))
    _ ≤ _ := r42_actual_cartesian_forcing_budget hD hUpper hLower hCont ht hlam hOldGeometry hRight
      d hM hMmax hK.measurableSet inter_subset_left
      (isCompact_Icc : IsCompact (rellichSquare L)) (fun _ hw ↦ hw.1.1) hArea hRadius hBall

#print axioms exists_r42_actual_comparison_extension_with_forcing_budget

end

end ABG4.Periodic
