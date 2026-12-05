module

public import ABG4.RellichR42TraceField
public import ABG4.RellichR42TraceOld
public import ABG4.RellichRoundedSlope

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich ABG4.RoundedGenerator
open ABG4.TaperedGenerator
open Filter Function Harmonic MeasureTheory Set
open scoped ContDiff

noncomputable section

private theorem r42ComparisonField_split (D : Set Space) (o : Space) (t lam : ℝ)
    (x : Ambient 2) (z : ℝ) :
    let U := r42OddOld D o t lam
    r42ComparisonField D o t lam (r42TracePoint x z) =
      (U (r42TracePoint x z) - r42Alpha U x * z) + r42Alpha U x * field x z := by
  simp only [r42ComparisonField, r42TaperedAlpha, r42B, field, r42TracePoint_horizontal, r42TracePoint_normal]
  ring

/-- The R42 comparison field on the literal rounded bottom satisfies the
pointwise trace-value budget used in the bulk energy estimate. -/
theorem r42_actual_comparison_value_trace_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) {x : Ambient 2}
    (hRadius : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
    |r42ComparisonField D o t lam (r42TracePoint x ((profile d).height x))| ≤
      (Certificate.U₀ : ℝ) := by
  let U := r42OddOld D o t lam
  let z := (profile d).height x
  let r := taperRoot d x
  have hDepth := profile_height_depth d x
  have hPlate : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := z) (by simp)).trans hRadius
  have hA := r42Alpha_abs_le_at_47_100 hD hUpper hLower hCont ht hlam hOldGeometry hRight hPlate
  have hOld := (r42_old_trace_taylor hD hUpper hLower hCont ht hlam hOldGeometry hRight hRadius).1
  have hz : |z| ≤ 2 * epsilon := by
    rw [abs_of_nonpos hDepth.2]
    linarith only [hDepth.1]
  have hOld' := hOld.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by norm_num))
  have hRoot : field x r = 0 := (taperRoot_spec d x).2
  have hF := r42_field_value_vertical_lipschitz x (taperRoot_depth d x).1 hDepth.1
  change |field x z - field x r| ≤ 151 * |z - r| at hF
  rw [hRoot, sub_zero] at hF
  have hGap := r42_taperedProfile_height_error d hT hL hV x
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hGap (by norm_num))
  change |r42ComparisonField D o t lam (r42TracePoint x z)| ≤ _
  rw [r42ComparisonField_split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hOld' (mul_le_mul hA hF' (abs_nonneg _) (by norm_num))).trans
    (by norm_num [Certificate.U₀, epsilon, Certificate.eps, Certificate.delta])

private theorem r42_actual_comparison_trace_fderiv_budget
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x)) {x : Ambient 2}
    (hP : DifferentiableAt ℝ (profile d).height x)
    (hPnorm : ‖fderiv ℝ (profile d).height x‖ ≤ 1)
    (hInterp : ‖fderiv ℝ (profile d).height x - fderiv ℝ (taperRoot d) x‖ ≤
      12500 * (Certificate.delta : ℝ))
    (hRadius : ‖r42TracePoint x ((profile d).height x)‖ ≤ 47/100) :
    let g := fun y ↦ r42ComparisonField D o t lam (r42TracePoint y ((profile d).height y))
    DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ (Certificate.U₁ : ℝ) := by
  let U := r42OddOld D o t lam
  let P := (profile d).height
  let α := r42Alpha U
  let g := fun y ↦ r42ComparisonField D o t lam (r42TracePoint y (P y))
  let g₀ := fun y ↦ α y * P y - U (r42TracePoint y (P y))
  let F := fun y ↦ field y (P y)
  have hDepth : P x ∈ Icc (-2 * epsilon) 0 := profile_height_depth d x
  have hSplit : g = -g₀ + α * F := by
    funext y
    change r42ComparisonField D o t lam (r42TracePoint y (P y)) = -g₀ y + α y * F y
    rw [r42ComparisonField_split]
    dsimp only [g₀, F, α, U]
    ring
  obtain ⟨_, h₀, hNorm₀⟩ := r42_smooth_old_trace_budget hD hUpper hLower hCont ht hlam hOldGeometry
    hRight hP hDepth hPnorm hRadius
  have hPlate : ‖r42Plate x‖ ≤ 47/100 := by
    simpa only [r42TracePoint_zero] using
      (r42TracePoint_norm_le_of_abs_le (x := x) (s := 0) (z := P x) (by simp)).trans hRadius
  have hA := r42Alpha_abs_le_at_47_100 hD hUpper hLower hCont ht hlam hOldGeometry hRight hPlate
  have hReg := (r42_old_trace_regular hD hUpper hLower hCont ht hlam hOldGeometry hRight).2 _ hPlate
  have hDA := (r42Alpha_fderiv_norm_le hReg.1).trans hReg.2.1
  have hα : DifferentiableAt ℝ α x := by
    have hd := hReg.1.fderiv_right (m := 1) (by norm_num)
    exact ((hd.comp x r42Plate.contDiff.contDiffAt).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hGap := r42_taperedProfile_height_error d hT hL hV x
  obtain ⟨hVal, hF, hDer⟩ := r42_field_trace_transport d hT hP hDepth.1
    ((hL x).trans (by norm_num))
  have hVal' := hVal.trans (mul_le_mul_of_nonneg_left hGap (by norm_num))
  have hDer' := hDer.trans (add_le_add (mul_le_mul_of_nonneg_left hInterp (by norm_num))
    (mul_le_mul_of_nonneg_left hGap (div_nonneg (by norm_num) epsilon_pos.le)))
  have hg0 : DifferentiableAt ℝ g₀ x := h₀
  have hFg : DifferentiableAt ℝ F x := hF
  have hMul := hα.hasFDerivAt.mul hFg.hasFDerivAt
  have hSum := hg0.hasFDerivAt.neg.add hMul
  have hg : HasFDerivAt g
      (-fderiv ℝ g₀ x + (α x • fderiv ℝ F x + F x • fderiv ℝ α x)) x := by
    rw [hSplit]
    exact hSum
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.fderiv]
  have hNorm : ‖-fderiv ℝ g₀ x‖ ≤ (2 : ℝ)^33 * epsilon := by
    simpa only [norm_neg] using hNorm₀
  refine ((norm_add_le _ _).trans (add_le_add hNorm (norm_add_le _ _))).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hh := add_le_add
    (mul_le_mul hA hDer' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 128))
    (mul_le_mul hVal' hDA (norm_nonneg _) (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) epsilon_pos.le) (sq_nonneg _))))
  refine (add_le_add_right hh _).trans ?_
  norm_num [Certificate.U₁, epsilon, Certificate.eps, Certificate.delta]

/-- Exact squared tangential estimate of the actual R42 comparison field on
the rounded cap in the projected variables used by the Brownian Rellich theorem. -/
theorem r42_actual_comparison_trace_budget_on
    {D : Set Space} {o : Space} {t lam H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    {S : Set Phase} (hS : MeasurableSet S)
    (hRadius : ∀ p ∈ S,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100) :
    ∀ᵐ p ∂volume.restrict S,
      rellichTraceGradSq ((profile d).height ∘ rellichHorizontalPoint)
        (r42ComparisonField D o t lam ∘ rellichCartesianPoint) p ≤ (Certificate.U₁ : ℝ)^2 := by
  let P := (profile d).height
  let g := fun x ↦ r42ComparisonField D o t lam (r42TracePoint x (P x))
  have hTr : rellichGraphTrace (P ∘ rellichHorizontalPoint)
      (r42ComparisonField D o t lam ∘ rellichCartesianPoint) = g ∘ rellichHorizontalPoint := by
    funext p
    exact congrArg (r42ComparisonField D o t lam) (r42TracePoint_cartesian p (P (rellichHorizontalPoint p))).symm
  filter_upwards [ae_r42_taperedProfile_fderiv_error d hT hL hV S,
    ae_restrict_mem (μ := volume) hS] with p hp hmem
  let x := rellichHorizontalPoint p
  have hSlope : ‖fderiv ℝ P x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
      (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hRad : ‖r42TracePoint x (P x)‖ ≤ 47/100 := by
    simpa only [x, r42TracePoint_cartesian] using hRadius p hmem
  obtain ⟨hg, hB⟩ := r42_actual_comparison_trace_fderiv_budget hD hUpper hLower hCont ht hlam
    hOldGeometry hRight d hT hL hV hp.1 hSlope hp.2 hRad
  change rellichSlopeSq (rellichGraphTrace (P ∘ rellichHorizontalPoint)
    (r42ComparisonField D o t lam ∘ rellichCartesianPoint)) p ≤ _
  rw [hTr, rellichSlopeSq_comp_horizontalPoint p hg]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

theorem r42_actual_comparison_trace_budget
    {D : Set Space} {o : Space} {t lam H L : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D (o + s • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hV : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (roundedNodeHeight (taperRoot d)))
    (hRadius : ∀ p ∈ rellichSquare L,
      ‖rellichCartesianPoint (p,(profile d).height (rellichHorizontalPoint p))‖ ≤ 47/100) :
    ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq ((profile d).height ∘ rellichHorizontalPoint)
        (r42ComparisonField D o t lam ∘ rellichCartesianPoint) p ≤ (Certificate.U₁ : ℝ)^2 :=
  r42_actual_comparison_trace_budget_on hD hUpper hLower hCont ht hlam hOldGeometry hRight
    d hT hL hV hRise measurableSet_Icc hRadius

#print axioms r42_actual_comparison_value_trace_budget
#print axioms r42_actual_comparison_trace_budget
#print axioms r42_actual_comparison_trace_budget_on

end
end ABG4.Periodic
