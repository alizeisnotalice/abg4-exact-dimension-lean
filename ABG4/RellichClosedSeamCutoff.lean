module

public import ABG4.RellichGraphFlatten
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace ABG4.Rellich

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Convolution Gradient NNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The distance ramp, with values zero up to radius twice the scale and one from three times it. -/
noncomputable def closedSeamRamp (S : Set E) (δ : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((infDist x S - 2 * δ) / δ))

private theorem closedSeamRamp_mem_Icc (S : Set E) (δ : ℝ) (x : E) :
    closedSeamRamp S δ x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem closedSeamRamp_zero {S : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : infDist x S ≤ 2 * δ) : closedSeamRamp S δ x = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
  exact max_eq_left ((min_le_right _ _).trans h)

private theorem closedSeamRamp_one {S : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : 3 * δ ≤ infDist x S) : closedSeamRamp S δ x = 1 := by
  have h : 1 ≤ (infDist x S - 2 * δ) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [closedSeamRamp, min_eq_left h]

private theorem lipschitzWith_closedSeamRamp (S : Set E) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (δ.toNNReal)⁻¹ (closedSeamRamp S δ) := by
  have hl : LipschitzWith (δ.toNNReal)⁻¹ (fun x ↦ (infDist x S - 2 * δ) / δ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have hd := (lipschitzWith_iff_dist_le_mul.mp (lipschitz_infDist_pt S)) x y
    rw [Real.dist_eq] at hd ⊢
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ,
      NNReal.coe_inv, Real.coe_toNNReal _ hδ.le, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ hδ.le
    simpa using hd
  exact (hl.const_min 1).const_max 0

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]

/-- The smoothing radius is exactly the inner radius of the final zero tube. -/
noncomputable def closedSeamBump {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : E) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

/-- A smooth cutoff whose geometry uses the distance to the seam itself. -/
noncomputable def closedSeamCutoff (S : Set E) {δ : ℝ} (hδ : 0 < δ) : E → ℝ :=
  graphMollify (closedSeamBump hδ) (closedSeamRamp S δ)

theorem contDiff_closedSeamCutoff (S : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (closedSeamCutoff S hδ) :=
  contDiff_graphMollify _ (lipschitzWith_closedSeamRamp S hδ).continuous

theorem closedSeamCutoff_zero {S : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : infDist x S ≤ δ) : closedSeamCutoff S hδ x = 0 := by
  have hx' := closedSeamRamp_zero hδ
    (show infDist x S ≤ 2 * δ by linarith)
  have hlocal (y : E) (hy : y ∈ ball x (closedSeamBump (E := E) hδ).rOut) :
      closedSeamRamp S δ y = closedSeamRamp S δ x := by
    rw [hx']
    have h := infDist_le_infDist_add_dist (x := y) (y := x) (s := S)
    have hy' : dist y x < δ := hy
    exact closedSeamRamp_zero hδ (by linarith)
  exact ((closedSeamBump hδ).normed_convolution_eq_right (μ := (volume : Measure E)) hlocal).trans hx'

theorem closedSeamCutoff_one {S : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : 4 * δ ≤ infDist x S) : closedSeamCutoff S hδ x = 1 := by
  have hx' := closedSeamRamp_one hδ
    (show 3 * δ ≤ infDist x S by linarith)
  have hlocal (y : E) (hy : y ∈ ball x (closedSeamBump (E := E) hδ).rOut) :
      closedSeamRamp S δ y = closedSeamRamp S δ x := by
    rw [hx']
    have h := infDist_le_infDist_add_dist (x := x) (y := y) (s := S)
    have hy' : dist y x < δ := hy
    rw [dist_comm] at hy'
    exact closedSeamRamp_one hδ (by linarith)
  exact ((closedSeamBump hδ).normed_convolution_eq_right (μ := (volume : Measure E)) hlocal).trans hx'

theorem closedSeamCutoff_mem_Icc (S : Set E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    closedSeamCutoff S hδ x ∈ Icc (0 : ℝ) 1 := by
  let φ := closedSeamBump (E := E) hδ
  let k := φ.normed (volume : Measure E)
  have hInt : Integrable (fun t ↦ k t * closedSeamRamp S δ (x - t)) :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable
      (lipschitzWith_closedSeamRamp S hδ).continuous x
  change (∫ t, k t * closedSeamRamp S δ (x - t)) ∈ Icc (0 : ℝ) 1
  constructor
  · exact integral_nonneg fun t ↦ mul_nonneg (φ.nonneg_normed t)
      (closedSeamRamp_mem_Icc S δ _).1
  · calc
      _ ≤ ∫ t, k t := integral_mono hInt φ.integrable_normed fun t ↦
        mul_le_of_le_one_right (φ.nonneg_normed t) (closedSeamRamp_mem_Icc S δ _).2
      _ = 1 := φ.integral_normed

theorem lipschitzWith_closedSeamCutoff (S : Set E) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (δ.toNNReal)⁻¹ (closedSeamCutoff S hδ) :=
  lipschitzWith_graphMollify _ (lipschitzWith_closedSeamRamp S hδ)

theorem norm_gradient_closedSeamCutoff_le (S : Set E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ‖∇ (closedSeamCutoff S hδ) x‖ ≤ 1 / δ := by
  have hn : ‖∇ (closedSeamCutoff S hδ) x‖ = ‖fderiv ℝ (closedSeamCutoff S hδ) x‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  rw [hn]
  simpa [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le, one_div] using
    norm_fderiv_le_of_lipschitz (x₀ := x) ℝ (lipschitzWith_closedSeamCutoff S hδ)

theorem tsupport_gradient_closedSeamCutoff_subset (S : Set E) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (∇ (closedSeamCutoff S hδ)) ⊆ (infDist · S) ⁻¹' Icc δ (4 * δ) := by
  have hc := (lipschitz_infDist_pt S).continuous
  apply closure_minimal _ (isClosed_Icc.preimage hc)
  intro x hx
  by_contra hy
  change ¬(δ ≤ infDist x S ∧ infDist x S ≤ 4 * δ) at hy
  rw [not_and_or, not_le, not_le] at hy
  have hn : ∇ (closedSeamCutoff S hδ) x = 0 := by
    rcases hy with h | h
    · have he : closedSeamCutoff S hδ =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (hc.continuousAt.eventually_lt tendsto_const_nhds h).mono
          fun y hy' ↦ closedSeamCutoff_zero hδ hy'.le
      rw [he.gradient_eq, gradient_fun_const]
    · have he : closedSeamCutoff S hδ =ᶠ[𝓝 x] fun _ ↦ 1 :=
        (tendsto_const_nhds.eventually_lt hc.continuousAt h).mono
          fun y hy' ↦ closedSeamCutoff_one hδ hy'.le
      rw [he.gradient_eq, gradient_fun_const]
  exact hx hn

theorem closedSeamCutoff_eventually_one {ι : Type*} {l : Filter ι} {S : Set E}
    (hS : IsClosed S) (hne : S.Nonempty) {δ : ι → ℝ} (hδ : ∀ j, 0 < δ j)
    (hlim : Tendsto δ l (𝓝 0)) {x : E} (hx : x ∉ S) :
    ∀ᶠ j in l, closedSeamCutoff S (hδ j) x = 1 := by
  have hdist : 0 < infDist x S := (hS.notMem_iff_infDist_pos hne).mp hx
  have hε : 0 < infDist x S / 4 := div_pos hdist (by norm_num)
  refine (hlim.eventually_lt_const hε).mono fun j hj ↦ closedSeamCutoff_one (hδ j) ?_
  linarith

end ABG4.Rellich
