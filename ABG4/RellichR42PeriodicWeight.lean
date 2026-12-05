module

public import ABG4.RellichR42PeriodicMean
public import ABG4.RellichSmoothExtension
public import ABG4.PhysicalEdgeStrip

@[expose] public section

namespace ABG4.Periodic

open ABG4.ReflectedKernel ABG4.Rellich ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic MeasureTheory Metric Set
open scoped ContDiff Gradient Real Topology

noncomputable section

/-- The Cartesian coordinates of the literal projected core. -/
def r42PeriodCoreSquare : Set Phase :=
  Icc (-(Certificate.d : ℝ)) (Certificate.d : ℝ) ×ˢ
    Icc (-(Certificate.d : ℝ)) (Certificate.d : ℝ)

/-- The old inward flux density pulled back onto its normalized plate. -/
def r42OldPhaseAlpha (D : Set Space) (o : Space) (t lam : ℝ) (p : Phase) : ℝ :=
  r42Alpha (r42OddOld D o t lam) (rellichHorizontalPoint p)

theorem r42_period_core_plate_radius {p : Phase} (hp : p ∈ r42PeriodCoreSquare) :
    ‖r42Plate (rellichHorizontalPoint p)‖ ≤ 355/1000 := by
  have hd : (Certificate.d:ℝ) ≤ 1/4 := by norm_num [Certificate.d, Certificate.a, Certificate.w]
  have hx : |p.1| ≤ 1/4 := (abs_le.mpr hp.1).trans hd
  have hy : |p.2| ≤ 1/4 := (abs_le.mpr hp.2).trans hd
  rw [r42Plate_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,rellichHorizontalPoint_apply]
  change p.1^2+p.2^2 ≤ _
  have hX : p.1^2 ≤ (1/4:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hx
  have hY : p.2^2 ≤ (1/4:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hy
  linarith only [hX,hY]

private theorem r42HorizontalPoint_opNorm_le : ‖rellichHorizontalPoint‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,rellichHorizontalPoint_apply]
  change p.1^2+p.2^2 ≤ _
  have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have hX := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hx
  have hY := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hy
  rw [sq_abs] at hX hY
  nlinarith only [hX,hY,sq_nonneg ‖p‖]

/-- The phase coefficient obtained from an odd normalized old profile. -/
def r42PhaseAlphaOf (U : Space → ℝ) (p : Phase) : ℝ :=
  r42Alpha U (rellichHorizontalPoint p)

/-- Continuations of the two old phase weights with their admitted values
and derivatives on the literal projected core. -/
def R42PhaseWeights (U : Space → ℝ) : Prop :=
    ∃ A B : Phase → ℝ, ContDiff ℝ 1 A ∧ ContDiff ℝ 1 B ∧
      ∀ p ∈ r42PeriodCoreSquare,
        A p = r42PhaseAlphaOf U p ∧ B p = A p * Real.log (A p) ∧
        A p ∈ Icc (1/16) 128 ∧ |B p| ≤ (2:ℝ)^12 ∧
        ‖fderiv ℝ A p‖ ≤ (2:ℝ)^30 ∧ ‖fderiv ℝ B p‖ ≤ (2:ℝ)^30

/-- Get the actual old phase weights from the old plate derivative and
its local derivative bounds. -/
theorem r42_phase_weights_of_reflected_old {U : Space → ℝ}
    (hA : ∀ p ∈ r42PeriodCoreSquare, r42PhaseAlphaOf U p ∈ Icc (1/16) 128)
    (hOld : ∀ p ∈ r42PeriodCoreSquare,
      ContDiffAt ℝ 3 U (r42Plate (rellichHorizontalPoint p)) ∧
        ‖iteratedFDeriv ℝ 2 U (r42Plate (rellichHorizontalPoint p))‖ ≤ (2:ℝ)^24) :
    R42PhaseWeights U := by
  let a := r42PhaseAlphaOf U
  let b := fun p : Phase ↦ a p * Real.log (a p)
  have hK : IsCompact r42PeriodCoreSquare := isCompact_Icc.prod isCompact_Icc
  have hReg (p : Phase) (hp : p ∈ r42PeriodCoreSquare) :
      ContDiffAt ℝ 2 a p ∧ ‖fderiv ℝ a p‖ ≤ (2:ℝ)^25 := by
    let x := rellichHorizontalPoint p
    obtain ⟨hU,hH⟩ := hOld p hp
    have hAlpha : ContDiffAt ℝ 2 (r42Alpha U) x :=
      (((hU.fderiv_right (m := 2) (by norm_num)).comp x r42Plate.contDiff.contDiffAt).clm_apply
        contDiffAt_const)
    have hDiff := (hAlpha.differentiableAt (by norm_num)).hasFDerivAt.comp
      p rellichHorizontalPoint.hasFDerivAt
    refine ⟨hAlpha.comp p rellichHorizontalPoint.contDiff.contDiffAt,?_⟩
    change ‖fderiv ℝ (r42Alpha U ∘ rellichHorizontalPoint) p‖ ≤ _
    rw [hDiff.fderiv]
    have hA' := (r42Alpha_fderiv_norm_le hU).trans hH
    exact (((fderiv ℝ (r42Alpha U) x).opNorm_comp_le rellichHorizontalPoint).trans
      (mul_le_mul hA' r42HorizontalPoint_opNorm_le (norm_nonneg _) (by norm_num))).trans
      (by norm_num)
  have hB (p : Phase) (hp : p ∈ r42PeriodCoreSquare) :
      ContDiffAt ℝ 2 b p ∧ |b p| ≤ (2:ℝ)^12 ∧ ‖fderiv ℝ b p‖ ≤ (2:ℝ)^30 := by
    obtain ⟨hc,hd⟩ := hReg p hp
    have hA' := hA p hp
    have hPos : 0 < a p := (by norm_num : (0:ℝ) < 1/16).trans_le hA'.1
    have hLog := r42_log_abs_le hA'.1 hA'.2
    refine ⟨hc.mul (hc.log hPos.ne'),?_,?_⟩
    · change |a p*Real.log (a p)| ≤ _
      rw [abs_mul,abs_of_pos hPos]
      exact (mul_le_mul hA'.2 hLog (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · let da := fderiv ℝ a p
      have ha : HasFDerivAt a da p := (hc.differentiableAt (by norm_num)).hasFDerivAt
      have hl := (Real.hasDerivAt_log hPos.ne').comp_hasFDerivAt p ha
      have hb : HasFDerivAt b ((Real.log (a p)+1) • da) p := by
        convert ha.mul hl using 1
        · rfl
        apply ContinuousLinearMap.ext
        intro v
        simp only [Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        field_simp [hPos.ne']
        ring
      rw [hb.fderiv,norm_smul,Real.norm_eq_abs]
      have h : |Real.log (a p)+1| ≤ 8 := by
        refine (abs_add_le (Real.log (a p)) 1).trans ?_
        rw [abs_one]
        linarith only [hLog]
      exact (mul_le_mul h hd (norm_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨O,hO,hKO,A,hAc,hAe⟩ := exists_contDiff_two_extension_of_localAt (A := univ)
    (v := a) hK (fun p hp ↦ ⟨a,(hReg p hp).1,EventuallyEq.rfl⟩)
  obtain ⟨V,hV,hKV,B,hBc,hBe⟩ := exists_contDiff_two_extension_of_localAt (A := univ)
    (v := b) hK (fun p hp ↦ ⟨b,(hB p hp).1,EventuallyEq.rfl⟩)
  refine ⟨A,B,hAc.of_le (by norm_num),hBc.of_le (by norm_num),?_⟩
  intro p hp
  have ho : ∀ᶠ v in 𝓝 p, v ∈ O := hO.mem_nhds (hKO hp)
  have hv : ∀ᶠ v in 𝓝 p, v ∈ V := hV.mem_nhds (hKV hp)
  have hAeq : A =ᶠ[𝓝 p] a := ho.mono (fun v hv ↦ hAe ⟨mem_univ _,hv⟩)
  have hBeq : B =ᶠ[𝓝 p] b := hv.mono (fun v hv ↦ hBe ⟨mem_univ _,hv⟩)
  have hα : a p ∈ Icc (1/16) 128 := hA p hp
  have habs := (hB p hp).2.1
  have hda := (hReg p hp).2
  have hdb := (hB p hp).2.2
  rw [← hAeq.eq_of_nhds] at hα
  rw [← hBeq.eq_of_nhds] at habs
  rw [← hAeq.fderiv_eq] at hda
  rw [← hBeq.fderiv_eq] at hdb
  exact ⟨hAeq.eq_of_nhds, hBeq.eq_of_nhds.trans (by dsimp [b]; rw [hAeq.eq_of_nhds]),
    hα, habs, hda.trans (by norm_num), hdb⟩


/-- The normalized old coefficient and its logarithmic weight admit global
smooth continuations retaining the exact values and first derivative bounds
on the physical core. -/
theorem r42_old_phase_weights_on_core
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0) :
    ∃ A B : Phase → ℝ, ContDiff ℝ 1 A ∧ ContDiff ℝ 1 B ∧
      ∀ p ∈ r42PeriodCoreSquare,
        A p = r42OldPhaseAlpha D o t lam p ∧ B p = A p * Real.log (A p) ∧
        A p ∈ Icc (1/16) 128 ∧ |B p| ≤ (2:ℝ)^12 ∧
        ‖fderiv ℝ A p‖ ≤ (2:ℝ)^30 ∧ ‖fderiv ℝ B p‖ ≤ (2:ℝ)^30 := by
  obtain ⟨_,hOld⟩ := r42_old_trace_regular hD hUpper hLower hCont ht hlam hOldGeometry hRight
  refine r42_phase_weights_of_reflected_old (U := r42OddOld D o t lam)
    (fun _ hp ↦ r42Alpha_bounds hD hUpper hLower hCont ht hlam hOldGeometry hRight
      (r42_period_core_plate_radius hp)) ?_
  intro p hp
  have h := hOld _ ((r42_period_core_plate_radius hp).trans (by norm_num))
  exact ⟨h.1,h.2.1⟩

#print axioms r42_old_phase_weights_on_core
#print axioms r42_phase_weights_of_reflected_old

end
end ABG4.Periodic
