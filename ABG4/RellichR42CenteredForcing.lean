module

public import ABG4.RellichR42ActualBulk
public import ABG4.RellichSmoothExtension

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Topology

noncomputable section

/-- The Cartesian chart and its inverse, viewed as a measurable equivalence. -/
def r42CartesianMeasurableEquiv : Space ≃ᵐ Phase × ℝ where
  toFun := cartCoordinates
  invFun := rellichCartesianPoint
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv := cartCoordinates_rellichCartesianPoint
  measurable_toFun := cartCoordinates.continuous.measurable
  measurable_invFun := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    have h : Continuous (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    exact (e.continuous.comp h).measurable

/-- On the centered radius-.469 window, forcing of the actual normalized
comparator satisfies the full R42 budget. The volume transport uses the
Cartesian measurable equivalence, with no positive-quadrant restriction. -/
theorem r42_actual_centered_forcing_budget
    {D E : Set Space} {o : Space} {t lam H : ℝ} (hD : IsOpen D) (hE : IsOpen E)
    (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    {G : Space → ℝ}
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42ComparisonField D o t lam) :
    (∫ y in r42PostSiteDomain E o t ∩ ball 0 (469/1000:ℝ), ((Δ G) y)^2) ≤
      (Certificate.forcing : ℝ)^2 := by
  let R := r42PostSiteDomain E o t ∩ ball (0:Space) (469/1000)
  let C := r42CartesianMeasurableEquiv
  let K := C.symm ⁻¹' R
  have hR : MeasurableSet R := ((r42PostSiteDomain_isOpen hE o t).inter isOpen_ball).measurableSet
  have hK : MeasurableSet K := hR.preimage C.symm.measurable
  have hNm (w : Phase × ℝ) (hw : w ∈ K) :
      ‖rellichCartesianPoint w‖ ≤ (469/1000:ℝ) :=
    (show ‖rellichCartesianPoint w‖ < (469/1000:ℝ) by
      have hh : rellichCartesianPoint w ∈ ball 0 (469/1000:ℝ) := hw.2
      simpa only [mem_ball, dist_zero_right] using hh).le
  have hF := r42_actual_comparison_forcing_budget_on_window
    hD hUpper hLower hCont ht hlam hOldGeometry hRight
    (M := 469/1000) (K := K) (by norm_num) (by norm_num [epsilon, Certificate.eps]) hK
    (fun w hw ↦ by
      let y := rellichCartesianPoint w
      have hy : y ∈ R := hw
      refine ⟨(profile_height_depth d (r42Horizontal y)).1.trans
        ((hGraph y hy.2).1 hy.1).le, ?_⟩
      exact (le_abs_self (y 2)).trans ((PiLp.norm_apply_le y 2).trans (hNm w hw)))
    isCompact_r42EnergyProjection
    (fun w hw ↦ by simpa only [cartCoordinates_rellichCartesianPoint] using hproj_r42EnergyProjection (hNm w hw))
    (by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (by norm_num) volume_r42EnergyProjection_le)
    (fun w hw ↦ by
      rw [r42Plate_norm_for_lift]
      exact (r42Horizontal_norm_le _).trans ((hNm w hw).trans (by norm_num)))
    (fun w hw ↦ by
      rw [mem_ball, dist_zero_right]
      exact (hNm w hw).trans_lt (by norm_num))
  have hPre : (cartCoordinates : Space → Phase × ℝ) ⁻¹' K = R := by
    change C ⁻¹' (C.symm ⁻¹' R) = R
    ext y
    simp
  let f := fun w : Phase × ℝ ↦ ((Δ (r42ComparisonField D o t lam)) (rellichCartesianPoint w))^2
  have hTransport := measurePreserving_cartCoordinates.setIntegral_preimage_emb C.measurableEmbedding f K
  change (∫ y in (cartCoordinates : Space → Phase × ℝ) ⁻¹' K, f (cartCoordinates y)) =
    ∫ w in K, f w at hTransport
  rw [hPre] at hTransport
  have hL (y : Space) (hy : y ∈ R) : (Δ G) y = (Δ (r42ComparisonField D o t lam)) y := by
    have hyN : ‖y‖ ≤ 47/100 :=
      (show ‖y‖ < (469/1000:ℝ) by simpa only [mem_ball, dist_zero_right] using hy.2).le.trans
        (by norm_num)
    exact (laplacian_congr_nhds (hGerm y hyN)).eq_of_nhds
  calc
    _ = ∫ y in R, f (cartCoordinates y) := by
      apply setIntegral_congr_fun hR
      intro x hx
      change ((Δ G) x)^2 =
        ((Δ (r42ComparisonField D o t lam)) (C.symm (C x)))^2
      rw [C.symm_apply_apply, hL x hx]
    _ = ∫ w in K, f w := hTransport
    _ ≤ _ := hF

/-- Global (C^2) extension retaining the exact normalized comparator germ
throughout the centered closed radius-.47 window. -/
theorem exists_r42_centered_comparison_extension
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ x, ‖x - o‖ ≤ (74 / 100 : ℝ) * t →
      (x ∈ D ↔ 0 < plateHeight r42Normal (x - o))) :
    ∃ G : Space → ℝ, ContDiff ℝ 2 G ∧
      ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42ComparisonField D o t lam := by
  let K := closedBall (0:Space) (47/100)
  let U := r42OddOld D o t lam
  let f := r42ComparisonField D o t lam
  obtain ⟨hU, hU'⟩ := r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry
  have hLoc (y : Space) (hy : y ∈ K) : ContDiffAt ℝ 2 f y := by
    let p := r42Plate (r42Horizontal y)
    have hyN : ‖y‖ ≤ 47/100 := by simpa [K, mem_closedBall, dist_zero_right] using hy
    have hyB : y ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hyN.trans_lt (by norm_num)
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      dsimp only [p]
      rw [r42Plate_norm_for_lift]
      exact (r42Horizontal_norm_le y).trans_lt (hyN.trans_lt (by norm_num))
    have hOld : ContDiffAt ℝ 3 U p :=
      ((hU' _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    have hA : ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y :=
      (((hOld.fderiv_right (m := 2) (by norm_num)).comp y
        (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const)
    have hχ : ContDiffAt ℝ 2 (cutoff ∘ r42Horizontal) y :=
      (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
    exact (hU y hyB).1.add ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
  obtain ⟨O, hO, hKO, G, hG, hEq⟩ :=
    ABG4.Rellich.exists_contDiff_two_extension_of_localAt (A := univ) (v := f)
      (isCompact_closedBall _ _) (fun y hy ↦ ⟨f,hLoc y hy,EventuallyEq.rfl⟩)
  refine ⟨G, hG, ?_⟩
  intro y hy
  have hyK : y ∈ K := by simpa [K, mem_closedBall, dist_zero_right] using hy
  have hNear : ∀ᶠ q in 𝓝 y, q ∈ O := hO.mem_nhds (hKO hyK)
  exact hNear.mono fun q hq ↦ hEq ⟨mem_univ _, hq⟩

/-- The full (W) budget for the actual normalized physical residual, with
centered forcing discharged and a genuine global (C^2) comparison germ. -/
theorem r42_actual_centered_bulk_energy
    {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hConnected : IsConnected E) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier D ∩ E,
      ‖p - o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (p-o) = 0)
    (hOldGeometry : ∀ p, ‖p - o‖ ≤ (74/100:ℝ)*t →
      (p ∈ D ↔ 0 < plateHeight r42Normal (p-o)))
    (hDepth : ∀ p ∈ E, ‖p - o‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < plateHeight r42Normal (p-o))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o+s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hRootVertical : ∀ x, (1/8:ℝ) ≤ fieldVertical x (taperRoot d x))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2) :
    let Q := r42PostSiteDomain E o t ∩ closedBall 0 (46/100:ℝ)
    IntegrableOn (fun y ↦ ‖∇ (r42Residual D E o t lam) y‖^2) Q ∧
      (∫ y in Q, ‖∇ (r42Residual D E o t lam) y‖^2) ≤ (Certificate.W : ℝ) := by
  have hOldLower : ∀ p ∈ D, -H ≤ planarHeight p := fun p hp ↦ hLower p (hDE hp)
  obtain ⟨G,hG,hGerm⟩ :=
    exists_r42_centered_comparison_extension hD hUpper hOldLower hContD ht hlam hOldGeometry
  have hFb := r42_actual_centered_forcing_budget hD hE hUpper hOldLower hContD ht hlam
    hOldGeometry hRight d hGraph hGerm
  exact r42_actual_bulk_energy_of_window_forcing hD hE hDE hConnected hUpper hLower
    hContD hContE hGraft o ht hlam hTraceGeometry hOldGeometry hDepth hRight
    d hT hRootSlope hRootVertical hGraph hG hGerm hFb

#print axioms r42_actual_centered_forcing_budget
#print axioms exists_r42_centered_comparison_extension
#print axioms r42_actual_centered_bulk_energy

end

end ABG4.Periodic
