module

public import ABG4.MixedHighStageArea
public import ABG4.SurfaceEntropy

@[expose] public section

namespace ABG4.MixedHighStageEntropy

open Filter Harmonic MeasureTheory MixedHighGridCoupling MixedHighStageArea PhysicalMixedLayout
open PhysicalStage RoundedGenerator Set SixFaces
open scoped BigOperators ENNReal

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem cell_entropy_of_area_le {X : Type*} [MeasurableSpace X] (σ : Measure X)
    [IsFiniteMeasure σ] {f : X → ℝ} (hf : Integrable f σ)
    (hE : Integrable (fun x => f x * Real.log (f x)) σ) (h0 : 0 ≤ᵐ[σ] f)
    {A : ℝ} (hA : 0 < A) (hArea : σ.real univ ≤ A) :
    (∫ x, f x ∂σ) * Real.log ((∫ x, f x ∂σ) / A) ≤ ∫ x, f x * Real.log (f x) ∂σ := by
  let w := ∫ x, f x ∂σ
  have hw : 0 ≤ w := integral_nonneg_of_ae h0
  rcases eq_or_lt_of_le hw with hw0 | hwpos
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae h0 hf).mp hw0.symm
    have hEntropy : (∫ x, f x*Real.log (f x) ∂σ) = 0 := by
      rw [integral_congr_ae (g := fun _ => 0) ?_,integral_zero]
      filter_upwards [hzero] with x hx
      change f x = 0 at hx
      rw [hx,zero_mul]
    change w * Real.log (w/A) ≤ _
    rw [← hw0,hEntropy,zero_mul]
  · have hv : 0 < σ.real univ := by
      apply lt_of_le_of_ne ENNReal.toReal_nonneg
      intro h
      have hσ := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff).mp h.symm)
      exact hwpos.ne' (by simp [w,hσ])
    refine (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hwpos hA) ?_) hw).trans
      (cell_surface_entropy σ f hf hE h0 hwpos hv)
    exact div_le_div_of_nonneg_left hw hv hArea

/-- Atom masses of a surface density in the exact centered fine grid. -/
def stageGridWeight (B : GeneratorBounds t) (m : ℕ) (f : Ambient 3 → ℝ)
    (i : TerminalOctadicGrid.Alphabet m) : ℝ :=
  ∫ x in TerminalOctadicGrid.label m ⁻¹' {i}, f x ∂stageSurfaceMeasure B m

private theorem sum_stageGridWeight (B : GeneratorBounds t) (m : ℕ) {f : Ambient 3 → ℝ}
    (hf : Integrable f (stageSurfaceMeasure B m)) :
    ∑ i, stageGridWeight B m f i = ∫ x, f x ∂stageSurfaceMeasure B m := by
  let C (i : TerminalOctadicGrid.Alphabet m) := TerminalOctadicGrid.label m ⁻¹' {i}
  have hCover : (⋃ i, C i) = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨TerminalOctadicGrid.label m x,rfl⟩
  have hDisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (disjoint_singleton.mpr hij).preimage _
  change ∑ i, (∫ x in C i, f x ∂stageSurfaceMeasure B m) = _
  rw [← integral_iUnion_fintype (TerminalOctadicGrid.measurableSet_label_fiber m) hDisj
    (fun _ => hf.integrableOn),hCover,setIntegral_univ]

/-- Jensen's lower bound for positive stage mass on the actual R42 root aperture.
Only nonnegativity and integrability of the supplied surface density are required. -/
theorem actual_preGridStage_grid_entropy_lower (B : GeneratorBounds t) (m : ℕ) {f : Ambient 3 → ℝ}
    (hf : Integrable f (stageSurfaceMeasure B m))
    (hE : Integrable (fun x => f x*Real.log (f x)) (stageSurfaceMeasure B m))
    (h0 : 0 ≤ᵐ[stageSurfaceMeasure B m] f)
    (hM : 0 < ∫ x, f x ∂stageSurfaceMeasure B m) :
    let M := ∫ x, f x ∂stageSurfaceMeasure B m
    2*(m:ℝ)*Real.log 8 + Real.log M - Real.log gridCapConstant -
        (∫ x, f x*Real.log (f x) ∂stageSurfaceMeasure B m)/M ≤
      gridEntropy (fun i => stageGridWeight B m f i/M) := by
  intro M
  let σ := stageSurfaceMeasure B m
  let A := gridCapConstant * octadicScale m^2
  have hA : 0 < A := mul_pos gridCapConstant_pos (pow_pos (octadicScale_pos _) _)
  have hW (i : TerminalOctadicGrid.Alphabet m) : 0 ≤ stageGridWeight B m f i :=
    integral_nonneg_of_ae (ae_restrict_of_ae h0)
  have hCap (i : TerminalOctadicGrid.Alphabet m) :
      stageGridWeight B m f i*Real.log (stageGridWeight B m f i/A) ≤
        stageGridWeight B m (fun x => f x*Real.log (f x)) i := by
    let C := TerminalOctadicGrid.label m ⁻¹' {i}
    apply cell_entropy_of_area_le (σ.restrict C) hf.integrableOn hE.integrableOn
      (ae_restrict_of_ae h0) hA
    rw [measureReal_restrict_apply_univ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (stageSurfaceMeasure_cell_le B m i)).trans_eq
      (ENNReal.toReal_ofReal hA.le)
  have h := grid_entropy_of_surface_caps _ _ hW hM hA (sum_stageGridWeight B m hf) hCap
  rw [sum_stageGridWeight B m hE] at h
  have hLog : Real.log A = Real.log gridCapConstant - 2*(m:ℝ)*Real.log 8 := by
    dsimp only [A]
    rw [Real.log_mul gridCapConstant_pos.ne' (pow_pos (octadicScale_pos _) _).ne',
      Real.log_pow,octadicScale,Real.log_inv,Real.log_pow]
    ring
  rw [hLog] at h
  convert h using 1
  ring

/-- The same finite-stage lower bound with the signed decrement supplied by
an independent flux-entropy theorem. -/
theorem actual_preGridStage_grid_entropy_of_decrement (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ} (hf : Integrable f (stageSurfaceMeasure B m))
    (hE : Integrable (fun x => f x*Real.log (f x)) (stageSurfaceMeasure B m))
    (h0 : 0 ≤ᵐ[stageSurfaceMeasure B m] f)
    (hM : 0 < ∫ x, f x ∂stageSurfaceMeasure B m) {decrement : ℝ}
    (hDec : (∫ x, f x*Real.log (f x) ∂stageSurfaceMeasure B m) ≤ -decrement) :
    let M := ∫ x, f x ∂stageSurfaceMeasure B m
    2*(m:ℝ)*Real.log 8 + Real.log M - Real.log gridCapConstant + decrement/M ≤
      gridEntropy (fun i => stageGridWeight B m f i/M) := by
  intro M
  have hl := actual_preGridStage_grid_entropy_lower B m hf hE h0 hM
  have hd := div_le_div_of_nonneg_right hDec hM.le
  rw [neg_div] at hd
  exact (by linarith only [hd] : _ ≤ _).trans hl

/-- The unnormalized finite-stage aperture law from the genuine root experiment. -/
def stageGridExitLaw (B : GeneratorBounds t) (m : ℕ) : Measure (Ambient 3) :=
  (rootExperiment.map (rootObservation (preGridStage B m))).restrict
    (openFootprintWindow ∩ (preGridStage B m)ᶜ)

private theorem real_withDensity_eq_integral {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {f : X → ℝ} (hf : Integrable f σ) (h0 : 0 ≤ᵐ[σ] f) {S : Set X} (hS : MeasurableSet S) :
    (σ.withDensity (fun x => ENNReal.ofReal (f x))).real S = ∫ x in S, f x ∂σ := by
  rw [measureReal_def,withDensity_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0) hf.integrableOn.aestronglyMeasurable]

/-- The observed finite-stage grid law satisfies the entropy lower bound
once its actual trace density and signed decrement are identified. -/
theorem actual_preGridStage_exit_grid_entropy_lower (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ}
    (hDensity : stageGridExitLaw B m =
      (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : Integrable f (stageSurfaceMeasure B m))
    (hE : Integrable (fun x => f x*Real.log (f x)) (stageSurfaceMeasure B m))
    (h0 : 0 ≤ᵐ[stageSurfaceMeasure B m] f)
    (hM : 0 < (stageGridExitLaw B m).real univ) {decrement : ℝ}
    (hDec : (∫ x, f x*Real.log (f x) ∂stageSurfaceMeasure B m) ≤ -decrement) :
    let M := (stageGridExitLaw B m).real univ
    2*(m:ℝ)*Real.log 8 + Real.log M - Real.log gridCapConstant + decrement/M ≤
      gridEntropy (fun i => (stageGridExitLaw B m).real (TerminalOctadicGrid.label m ⁻¹' {i})/M) := by
  intro M
  have hM' : M = ∫ x, f x ∂stageSurfaceMeasure B m := by
    dsimp only [M]
    rw [hDensity,real_withDensity_eq_integral hf h0 MeasurableSet.univ,setIntegral_univ]
  have hCell (i : TerminalOctadicGrid.Alphabet m) :
      (stageGridExitLaw B m).real (TerminalOctadicGrid.label m ⁻¹' {i}) = stageGridWeight B m f i := by
    rw [hDensity,real_withDensity_eq_integral hf h0 (TerminalOctadicGrid.measurableSet_label_fiber m i)]
    rfl
  have h := actual_preGridStage_grid_entropy_of_decrement B m hf hE h0 (hM' ▸ hM) hDec
  simp_rw [hCell,hM']
  exact h

end
end ABG4.MixedHighStageEntropy
