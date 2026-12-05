module

public import ABG4.RellichR42ForcingBudget

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel Harmonic MeasureTheory Metric Set
open ContinuousLinearMap InnerProductSpace
open scoped ContDiff Laplacian

noncomputable section

private theorem r42Plate_normal_zero (x : Ambient 2) :
    plateHeight r42Normal (r42Plate x) = 0 := by
  rw [plateHeight_apply, real_inner_comm]
  simp [r42Normal, r42Plate, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- On the tapered site window the actual normalized old plate coefficient
lies between (1/16) and (128). -/
theorem r42Alpha_bounds {D : Set Space} {o : Space} {x : Ambient 2} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ p ∈ D, -H ≤ planarHeight p)
    (hCont : Continuous (planarFluxPotential D)) (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ p, ‖p - o‖ ≤ (74 / 100 : ℝ) * t →
      (p ∈ D ↔ 0 < plateHeight r42Normal (p - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0) (hx : ‖r42Plate x‖ ≤ 355 / 1000) :
    r42Alpha (r42OddOld D o t lam) x ∈ Icc (1/16) 128 := by
  let U := r42OddOld D o t lam
  let p := r42Plate x
  have hn : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  obtain ⟨hc, h0, hz, hs, hl⟩ :=
    oldSiteProfile_flat_data hD hUpper hLower hCont ht (mul_pos ht hlam) hOldGeometry
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative hn ht hlam hRight hc h0 hz hs hl
  have h := oddHalfBallData_normal_bounds_at_47_100_and_355_1000 hn hc h0 hz hs hl hNorm
  have hS := (r42OddOld_harmonic hD hUpper hLower hCont ht hlam hOldGeometry).2
  have hp : p ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_lt (by norm_num)
  have hAt : DifferentiableAt ℝ U p :=
    ((hS p hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have heq : deriv (fun s : ℝ ↦ U (p + s • r42Normal)) 0 = r42Alpha U x := by
    have hf := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const r42Normal)
    have hU : HasFDerivAt U (fderiv ℝ U p) (p + (0 : ℝ) • r42Normal) := by
      simpa only [zero_smul, add_zero] using hAt.hasFDerivAt
    have hh : HasDerivAt (fun s : ℝ ↦ U (p + s • r42Normal)) (r42Alpha U x) 0 := by
      convert hU.comp_hasDerivAt (0 : ℝ) hf using 1
      · rfl
      · simp [r42Alpha, p]
    exact hh.deriv
  exact ⟨heq ▸ h.2 p hx (r42Plate_normal_zero x),
    heq ▸ h.1 p (hx.trans (by norm_num)) (r42Plate_normal_zero x)⟩

private theorem r42Cartesian_contDiff : ContDiff ℝ 2 rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ 2
      (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

private theorem r42Alpha_lift_contDiffAt {U : Space → ℝ} {y : Space}
    (hU : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y))) :
    ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y := by
  have h' : ContDiffAt ℝ 2 (fderiv ℝ U) (r42Plate (r42Horizontal y)) :=
    hU.fderiv_right (by norm_num)
  exact (h'.comp y (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const

/-- The actual bulk-gradient forcing has ordinary local continuity on the
comparison window, including points on the bottom of the rounded cap. -/
theorem r42BulkGradientForcingOf_continuousAt
    {U : Space → ℝ} {y : Space}
    (hU : ContDiffAt ℝ 3 U (r42Plate (r42Horizontal y))) :
    ContinuousAt (r42BulkGradientForcingOf U) y := by
  let A := r42Alpha U ∘ r42Horizontal
  have hA : ContinuousAt (fderiv ℝ A) y :=
    (r42Alpha_lift_contDiffAt hU).continuousAt_fderiv (by norm_num)
  have hB : ContinuousAt (fderiv ℝ r42B) y :=
    r42B_contDiff.contDiffAt.continuousAt_fderiv (by norm_num)
  have hχ : ContinuousAt (TaperedGenerator.cutoff ∘ r42Horizontal) y :=
    (TaperedGenerator.cutoff_continuous.comp r42Horizontal.continuous).continuousAt
  unfold r42BulkGradientForcingOf
  have h (i : Fin 2) :
      ContinuousAt (fun z ↦ fderiv ℝ A z (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc) *
        fderiv ℝ r42B z (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)) y :=
    (hA.clm_apply continuousAt_const).mul (hB.clm_apply continuousAt_const)
  simp only [Fin.sum_univ_two]
  exact (continuousAt_const.mul hχ).mul ((h 0).add (h 1))

theorem r42BulkGradientForcing_continuousAt
    {D : Set Space} {o y : Space} {t lam : ℝ}
    (hU : ContDiffAt ℝ 3 (r42OddOld D o t lam) (r42Plate (r42Horizontal y))) :
    ContinuousAt (r42BulkGradientForcing D o t lam) y :=
  r42BulkGradientForcingOf_continuousAt hU

/-- The actual fourth forcing term is square-integrable on the portion of
the rounded cap in the old plate comparison window. -/
theorem r42BulkGradientForcing_sq_integrableOn
    {D : Set Space} {o : Space} {t lam : ℝ}
    (hU : ContDiffOn ℝ ∞ (r42OddOld D o t lam) (ball 0 (74 / 100)))
    {T : Phase → ℝ} (d : TaperedGenerator.PeriodicGraphData T)
    {L M : ℝ} {K : Set (Phase × ℝ)}
    (hK : K ⊆ rellichGraphCap ((TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M)
    (hRadius : ∀ w ∈ K, ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ 47 / 100) :
    IntegrableOn (fun w ↦ (r42BulkGradientForcing D o t lam (rellichCartesianPoint w))^2) K := by
  let X := { w | ‖r42Plate (r42Horizontal (rellichCartesianPoint w))‖ ≤ (47 / 100 : ℝ) }
  let R := rellichGraphCap ((TaperedGenerator.profile d).height ∘ rellichHorizontalPoint) L M
  have hX : IsClosed X :=
    isClosed_le (r42Plate.continuous.comp
      (r42Horizontal.continuous.comp r42Cartesian_contDiff.continuous)).norm continuous_const
  have hR : IsCompact R := isCompact_rellichGraphCap
    ((TaperedGenerator.profile d).continuous_height.comp rellichHorizontalPoint.continuous) L M
  have hC : ContinuousOn (fun w ↦ (r42BulkGradientForcing D o t lam (rellichCartesianPoint w))^2)
      (R ∩ X) := by
    intro w hw
    let p := r42Plate (r42Horizontal (rellichCartesianPoint w))
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact (show ‖p‖ ≤ 47/100 from hw.2).trans_lt (by norm_num)
    have hAt : ContDiffAt ℝ 3 (r42OddOld D o t lam) p :=
      ((hU p hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    exact (((r42BulkGradientForcing_continuousAt hAt).comp r42Cartesian_contDiff.continuous.continuousAt).pow 2).continuousWithinAt
  exact (hC.integrableOn_compact (hR.inter_right hX)).mono_set fun w hw ↦ ⟨hK hw, hRadius w hw⟩

/-- The coordinate Laplacian consumed by the Rellich estimate agrees with
the physical Laplacian of the actual normalized residual. -/
theorem cartLaplacian_r42Residual {D E : Set Space} {o : Space} {w : Phase × ℝ} {t lam H : ℝ}
    (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    (hLower : ∀ p ∈ E, -H ≤ planarHeight p) (hw : o + t • rellichCartesianPoint w ∈ E)
    (hOld : HarmonicOnNhd (r42OddOld D o t lam) (Metric.ball 0 (74 / 100)))
    (hwB : rellichCartesianPoint w ∈ Metric.ball 0 (74 / 100))
    (hPlate : ContDiffAt ℝ 3 (r42OddOld D o t lam)
      (r42Plate (r42Horizontal (rellichCartesianPoint w)))) :
    cartLaplacian (r42Residual D E o t lam ∘ rellichCartesianPoint) w =
      (Δ (r42Residual D E o t lam)) (rellichCartesianPoint w) := by
  let y := rellichCartesianPoint w
  let U := r42OddOld D o t lam
  let mapping := fun x : Space ↦ o + t • x
  have hPot : ContDiffAt ℝ 2 (normalizedPotential E (t * lam)) (mapping y) :=
    (((Harmonic.contDiffOn_planarFluxPotential hE hUpper hLower).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)).div_const (t * lam) _ hw).contDiffAt (hE.mem_nhds hw)
  have hMap : ContDiffAt ℝ 2 mapping y := by dsimp [mapping]; fun_prop
  have hV := hPot.comp y hMap
  have hU := (hOld y hwB).1
  have hA := r42Alpha_lift_contDiffAt hPlate
  have hχ : ContDiffAt ℝ 2 (TaperedGenerator.cutoff ∘ r42Horizontal) y :=
    (TaperedGenerator.cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
  have hC : ContDiffAt ℝ 2 (r42Residual D E o t lam) y :=
    (hV.sub hU).sub ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
  have hxy : cartCoordinates y = w := cartCoordinates_rellichCartesianPoint w
  have hF : ContDiffAt ℝ 2 (r42Residual D E o t lam ∘ rellichCartesianPoint) (cartCoordinates y) := by
    rw [hxy]
    exact hC.comp w r42Cartesian_contDiff.contDiffAt
  have hcomp :
      (r42Residual D E o t lam ∘ rellichCartesianPoint) ∘ cartCoordinates =
        r42Residual D E o t lam := by
    funext x
    change r42Residual D E o t lam (rellichCartesianPoint (cartCoordinates x)) = _
    congr
    ext i
    fin_cases i <;> rfl
  calc
    _ = cartLaplacian (r42Residual D E o t lam ∘ rellichCartesianPoint) (cartCoordinates y) :=
      congrArg _ hxy.symm
    _ = _ := by rw [cartLaplacian_eq_laplacian_of_contDiffAt y hF, hcomp]

#print axioms r42Alpha_bounds
#print axioms r42BulkGradientForcing_continuousAt
#print axioms r42BulkGradientForcing_sq_integrableOn
#print axioms cartLaplacian_r42Residual

end

end ABG4.Periodic
