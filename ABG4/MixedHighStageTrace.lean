module

public import ABG4.MixedHighStageTraceGeometry
public import ABG4.MixedHighStageEntropy
public import ABG4.PhysicalWordComparison
public import ABG4.BrownianAffineReflection
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace ABG4.MixedHighStageTrace

open ABG4.ReflectedKernel Filter Harmonic MeasureTheory Metric MixedHighGridCoupling
open MixedHighStageArea MixedHighStageEntropy MixedHighStageTraceGeometry MixedPhaseGeometry
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

/-- The literal number of sites installed before the centered width grid. -/
def preGridStageIndex (t : Ambient 2 → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cutoff t 1 n

def preGridGraft (B : GeneratorBounds t) (m : ℕ) : Set (Ambient 3) :=
  graftStage 1 (positiveProfile B) (tree t 1).site (preGridStageIndex t m)

private theorem preGridStage_eq_stage (B : GeneratorBounds t) (m : ℕ) :
    preGridStage B m = stage B 1 (preGridStageIndex t m) := by cases m <;> rfl

theorem preGridStage_eq_horizontalRoot (B : GeneratorBounds t) (m : ℕ) :
    preGridStage B m = horizontalRoot (preGridGraft B m) := by cases m <;> rfl

theorem isOpen_preGridStage (B : GeneratorBounds t) (m : ℕ) : IsOpen (preGridStage B m) := by
  rw [preGridStage_eq_stage]
  exact fluidStage_open 1 (positiveProfile B) (tree t 1).site _

private theorem preGridGraft_subset_pyramid (B : GeneratorBounds t) (m : ℕ) :
    preGridGraft B m ⊆ horizontalPyramid :=
  graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root _

theorem preGridStage_contains_upper (B : GeneratorBounds t) (m : ℕ) :
    upperHalfSpace 2 ⊆ preGridStage B m := by
  rw [preGridStage_eq_horizontalRoot]
  exact subset_union_left

theorem preGridStage_lowerHeight (B : GeneratorBounds t) (m : ℕ) :
    ∀ x ∈ preGridStage B m, -(1/10:ℝ) ≤ x.ofLp 2 := by
  rw [preGridStage_eq_horizontalRoot]
  exact horizontalRoot_bounded_below (preGridGraft_subset_pyramid B m)

private theorem stageGridExitLaw_eq_horizontalRootMeasure (B : GeneratorBounds t) (m : ℕ) :
    stageGridExitLaw B m = horizontalRootMeasure (preGridGraft B m) := by cases m <;> rfl

/-- The actual finite entrance experiment has positive aperture mass at every stage. -/
theorem stageGridExitLaw_mass_pos (B : GeneratorBounds t) (m : ℕ) :
    0 < (stageGridExitLaw B m).real univ := by
  rw [stageGridExitLaw_eq_horizontalRootMeasure]
  have hU := isOpen_preGridStage B m
  rw [preGridStage_eq_horizontalRoot] at hU
  exact ENNReal.toReal_pos (horizontalRootMeasure_univ_pos (preGridGraft_subset_pyramid B m) hU).ne'
    (measure_ne_top _ _)

/-- The true finite aperture experiment equals unrestricted planar flux
restricted to the physical exit surface, including time-zero plane hits. -/
theorem stageGridExitLaw_eq_planarFlux (B : GeneratorBounds t) (m : ℕ) :
    stageGridExitLaw B m = (planarEntranceMeasure (isOpen_preGridStage B m)).restrict (stageSurface B m) := by
  let μ := planarEntranceMeasure (isOpen_preGridStage B m)
  have hFront : μ (frontier (preGridStage B m))ᶜ = 0 :=
    outward_planarEntranceMeasure_frontier_compl (isOpen_preGridStage B m)
      (preGridStage_contains_upper B m) (preGridStage_lowerHeight B m)
  ext A hA
  rw [Measure.restrict_apply hA]
  have hR : stageGridExitLaw B m A = stageGridExitLaw B m (A ∩ openFootprintWindow) := by
    rw [stageGridExitLaw, Measure.restrict_apply hA,
      Measure.restrict_apply (hA.inter isOpen_openFootprintWindow.measurableSet)]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [hR,stageGridExitLaw_eq_horizontalRootMeasure]
  have hU := isOpen_preGridStage B m
  rw [preGridStage_eq_horizontalRoot] at hU
  rw [horizontalRootMeasure_apply_eq_planarEntranceMeasure (preGridGraft_subset_pyramid B m) hU
    (hA.inter isOpen_openFootprintWindow.measurableSet) inter_subset_right]
  have hEq : planarEntranceMeasure hU = μ := by cases m <;> rfl
  rw [hEq]
  change μ (A ∩ openFootprintWindow) = μ (A ∩ stageSurface B m)
  rw [← measure_inter_conull (s := A ∩ openFootprintWindow) hFront]
  congr 1
  ext x
  simp only [stageSurface,mem_inter_iff]
  tauto

private theorem affineFace_range (c : Ambient 3) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) :
    range (affineFaceEmbed c L) = {x | ⟪x-c,affineFaceNormal L⟫_ℝ = 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact affineFaceEmbed_inner_normal c L y
  · intro hx
    let u := (affineFaceChart c L).symm x
    have hu : affineFaceChart c L u = x := (affineFaceChart c L).apply_symm_apply x
    have h0 : planarHeight u = 0 := (affineFaceChart_inner_normal c L u).symm.trans
      (hu.symm ▸ hx)
    refine ⟨dropLast u,?_⟩
    have he : planeEmbed (dropLast u) = u := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change (Fin.snoc (α := fun _ : Fin 3 => ℝ) (dropLast u).ofLp 0 (Fin.last 2)) = _
        rw [Fin.snoc_last]
        exact h0.symm
      · exact Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) _ _ _
    change affineFaceChart c L (planeEmbed (dropLast u)) = x
    rwa [he]

private theorem frontier_inter_halfspace_ball {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    {L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3}
    (h : ∀ x ∈ ball z r, x ∈ D ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    frontier D ∩ ball z r = range (affineFaceEmbed z L) ∩ ball z r := by
  let n := affineFaceNormal L
  let P := plateHeight n
  let F := fun x : Ambient 3 => P (x-z)
  have hP : Function.Surjective P := by
    intro q
    refine ⟨q • n,?_⟩
    rw [show P (q • n) = ⟪q • n,n⟫_ℝ from plateHeight_apply _ _,real_inner_smul_left,
      real_inner_self_eq_norm_sq,show ‖n‖ = 1 from norm_affineFaceNormal L]
    ring
  have hFOpen : IsOpenMap F := (P.isOpenMap hP).comp (Homeomorph.subRight z).isOpenMap
  have hFCont : Continuous F := P.continuous.comp (continuous_id.sub continuous_const)
  have hSame : D ∩ ball z r = (F ⁻¹' Ioi 0) ∩ ball z r := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Ioi,F,P,n,plateHeight_apply]
    exact and_congr_left fun hx => h x hx
  rw [← frontier_inter_open_inter isOpen_ball,hSame,frontier_inter_open_inter isOpen_ball,
    ← hFOpen.preimage_frontier_eq_frontier_preimage hFCont,frontier_Ioi,affineFace_range]
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_ofPred_eq,F,P,n,plateHeight_apply]

/-- The normalized area at a regular point is exactly orthonormal affine
chart area, and the actual flux is its classical inward derivative. -/
theorem actual_local_affine_planarFlux {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {z : Ambient 3} {R : ℝ} (hR : 0 < R) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hHalf : ∀ x ∈ ball z R, x ∈ D ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (planarFluxPotential D)
        (closedBall z (R/4) ∩ {x | 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ}) ∧
      (planarEntranceMeasure hD).restrict (ball z (R/4)) =
        ((μHE[2] : Measure (Ambient 3)).restrict (frontier D ∩ ball z (R/4))).withDensity
          (fun x => ENNReal.ofReal (fderiv ℝ g x (affineFaceNormal L))) := by
  obtain ⟨g,hg,hAgree⟩ := exists_smooth_planarFluxPotential_of_halfBall hD hUpper hLower hR
    (norm_affineFaceNormal L) (by simpa only [plateHeight_apply] using hHalf)
  refine ⟨g,hg,(by simpa only [plateHeight_apply] using hAgree),?_⟩
  have hSub : ball z (R/4) ⊆ ball z R := ball_subset_ball (by linarith)
  have hSmall := fun x hx => hHalf x (hSub hx)
  have h := planarEntranceMeasure_restrict_affineFace_eq z L hD isOpen_ball hUpper hLower hSmall
    (hg.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (fun x hx => hAgree ⟨ball_subset_closedBall hx.1,by simpa only [mem_ofPred_eq,plateHeight_apply] using hx.2⟩)
  rw [h,affineFaceDerivativeMeasure,restrict_withDensity isOpen_ball.measurableSet]
  rw [affineFaceArea,← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    (isometry_affineFaceEmbed z L).map_euclideanHausdorffMeasure,Measure.restrict_restrict isOpen_ball.measurableSet,
    inter_comm (ball z (R/4)),← frontier_inter_halfspace_ball hSmall]

instance stageGridExitLaw_isFiniteMeasure (B : GeneratorBounds t) (m : ℕ) :
    IsFiniteMeasure (stageGridExitLaw B m) := by
  rw [stageGridExitLaw_eq_horizontalRootMeasure]
  infer_instance

/-- On each regular physical patch, the true aperture law has its explicit
smooth inward trace against the true Euclidean surface measure. -/
theorem actual_stageGridExitLaw_affine_patch (B : GeneratorBounds t) (m : ℕ)
    {z : Ambient 3} {r : ℝ} (hr : 0 < r) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (h : ∀ x ∈ ball z r, x ∈ preGridStage B m ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (planarFluxPotential (preGridStage B m))
        (closedBall z (r/4) ∩ {x | 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ}) ∧
      (stageGridExitLaw B m).restrict (ball z (r/4)) =
        ((stageSurfaceMeasure B m).restrict (ball z (r/4))).withDensity
          (fun x => ENNReal.ofReal (fderiv ℝ g x (affineFaceNormal L))) := by
  obtain ⟨g,hg,hAgree,hFlux⟩ := actual_local_affine_planarFlux (isOpen_preGridStage B m)
    (preGridStage_contains_upper B m) (preGridStage_lowerHeight B m) hr L h
  let V := ball z (r/4)
  have hV : MeasurableSet V := isOpen_ball.measurableSet
  let S := stageSurface B m
  have hS : MeasurableSet S := measurableSet_stageSurface B m
  refine ⟨g,hg,hAgree,?_⟩
  rw [stageGridExitLaw_eq_planarFlux,Measure.restrict_restrict hV,inter_comm V,
    ← Measure.restrict_restrict hS,hFlux,restrict_withDensity hS]
  congr 1
  rw [stageSurfaceMeasure,Measure.restrict_restrict hS,Measure.restrict_restrict hV]
  congr 1
  ext x
  exact ⟨fun hx => ⟨hx.2.2,hx.1⟩,fun hx => ⟨hx.2,⟨hx.2.1,hx.1⟩⟩⟩

/-- For the actual finite-stage entrance law, the affine pieces give
absolute continuity and the remaining finite line family is polar. -/
theorem stageGridExitLaw_absolutelyContinuous (B : GeneratorBounds t) (m : ℕ) :
    stageGridExitLaw B m ≪ stageSurfaceMeasure B m := by
  let D := preGridStage B m
  let S := stageSurface B m
  let Z := finiteStageSeams B 1 (preGridStageIndex t m)
  let ν := stageGridExitLaw B m
  let σ := stageSurfaceMeasure B m
  have hZ : ν Z = 0 := by
    change stageGridExitLaw B m Z = 0
    rw [stageGridExitLaw_eq_planarFlux]
    apply le_antisymm _ zero_le
    exact (Measure.restrict_le_self Z).trans_eq
      (planarEntranceMeasure_null_of_lineCover (isOpen_preGridStage B m)
        (preGridStage_contains_upper B m) (preGridStage_lowerHeight B m)
        (finiteStageSeams_lineCover B 1 (preGridStageIndex t m)))
  have hS : ν Sᶜ = 0 := by
    change stageGridExitLaw B m Sᶜ = 0
    rw [stageGridExitLaw_eq_planarFlux,Measure.restrict_apply (measurableSet_stageSurface B m).compl,
      compl_inter_self,measure_empty]
  have hChart (x : ↥(S \ Z)) : AffineFaceAt D x := by
    have hx : (x : Ambient 3) ∈ frontier (stage B 1 (preGridStageIndex t m)) := by
      rw [← preGridStage_eq_stage]
      exact x.property.1.1
    change AffineFaceAt (preGridStage B m) x
    rw [preGridStage_eq_stage]
    exact affineFaceAt_stage_off_seams B 1 _ hx x.property.2
  choose r L hr hHalf using hChart
  let V (x : ↥(S \ Z)) := ball (x : Ambient 3) (r x/4)
  have hCover : S \ Z ⊆ ⋃ x, V x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num))⟩
  obtain ⟨I,hI,hICover⟩ := (HereditarilyLindelofSpace.isLindelof (S \ Z)).elim_countable_subcover V
    (fun _ => isOpen_ball) hCover
  intro A hA
  have hCap (x : ↥(S \ Z)) : ν (A ∩ V x) = 0 := by
    rw [← Measure.restrict_apply' (isOpen_ball.measurableSet : MeasurableSet (V x))]
    obtain ⟨g,_,_,hg⟩ := actual_stageGridExitLaw_affine_patch B m (hr x) (L x) (hHalf x)
    change (stageGridExitLaw B m).restrict (V x) A = 0
    rw [show (stageGridExitLaw B m).restrict (V x) = _ from hg]
    apply withDensity_absolutelyContinuous _ _
    rw [Measure.restrict_apply' (isOpen_ball.measurableSet : MeasurableSet (V x))]
    exact measure_mono_null inter_subset_left hA
  apply measure_mono_null (t := (Sᶜ ∪ Z) ∪ ⋃ x ∈ I, A ∩ V x)
  · intro x hx
    by_cases hSx : x ∈ S \ Z
    · obtain ⟨c,hcI,hc⟩ := mem_iUnion₂.mp (hICover hSx)
      exact Or.inr (mem_iUnion₂.mpr ⟨c,hcI,hx,hc⟩)
    · exact Or.inl (by simpa only [mem_union,mem_compl_iff,Set.mem_sdiff,not_and_or,not_not] using hSx)
  apply measure_union_null (measure_union_null hS hZ)
  let _ := hI.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun x => hCap x

/-- A single nonnegative integrable density for the full finite aperture law. -/
theorem actual_preGridStage_integrable_trace (B : GeneratorBounds t) (m : ℕ) :
    ∃ f : Ambient 3 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      0 < ∫ x, f x ∂stageSurfaceMeasure B m := by
  let ν := stageGridExitLaw B m
  let σ := stageSurfaceMeasure B m
  let _ : IsFiniteMeasure ν := stageGridExitLaw_isFiniteMeasure B m
  let _ : IsFiniteMeasure σ := stageSurfaceMeasure_isFiniteMeasure B m
  let _ : ν.HaveLebesgueDecomposition σ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  let ρ := ν.rnDeriv σ
  let f x := (ρ x).toReal
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hf : Measurable f := hρ.ennreal_toReal
  have hFinite := Measure.rnDeriv_lt_top ν σ
  have hInt : Integrable f σ :=
    ⟨hf.aestronglyMeasurable,hasFiniteIntegral_toReal_of_lintegral_ne_top
      (Measure.lintegral_rnDeriv_lt_top _ _).ne⟩
  have hEq : ν = σ.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← Measure.withDensity_rnDeriv_eq ν σ (stageGridExitLaw_absolutelyContinuous B m)]
    exact withDensity_congr_ae (hFinite.mono fun _ hx => (ENNReal.ofReal_toReal hx.ne).symm)
  refine ⟨f,hf,fun _ => ENNReal.toReal_nonneg,hInt,hEq,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hf.aestronglyMeasurable,
    ← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hEq]
  exact stageGridExitLaw_mass_pos B m

/-- On a regular patch, every nonnegative version of the global trace
agrees almost everywhere with the positive inward derivative of a smooth profile. -/
theorem actual_stage_trace_eq_inward_derivative (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ} (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x)
    (hDensity : stageGridExitLaw B m =
      (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)))
    {z : Ambient 3} {r : ℝ} (hr : 0 < r) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (h : ∀ x ∈ ball z r, x ∈ preGridStage B m ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (planarFluxPotential (preGridStage B m))
        (closedBall z (r/4) ∩ {x | 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ}) ∧
      f =ᵐ[(stageSurfaceMeasure B m).restrict (ball z (r/4))]
        fun x => max 0 (fderiv ℝ g x (affineFaceNormal L)) := by
  obtain ⟨g,hg,hAgree,hFlux⟩ := actual_stageGridExitLaw_affine_patch B m hr L h
  have hd : Continuous (fun x => fderiv ℝ g x (affineFaceNormal L)) :=
    ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  rw [hDensity,restrict_withDensity isOpen_ball.measurableSet] at hFlux
  have hh := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
    hd.measurable.ennreal_ofReal.aemeasurable).mp hFlux
  refine ⟨g,hg,hAgree,?_⟩
  filter_upwards [hh] with x hx
  have h' := congrArg ENNReal.toReal hx
  rwa [ENNReal.toReal_ofReal (hNonneg x),ENNReal.toReal_ofReal',max_comm] at h'

/-- On each smaller closed regular patch the true trace has finite entropy. -/
theorem actual_stage_entropy_integrable_on_closed_affine_patch (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ} (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x)
    (hDensity : stageGridExitLaw B m =
      (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)))
    {z : Ambient 3} {r : ℝ} (hr : 0 < r) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (h : ∀ x ∈ ball z r, x ∈ preGridStage B m ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    IntegrableOn (fun x => f x * Real.log (f x)) (closedBall z (r/8)) (stageSurfaceMeasure B m) := by
  obtain ⟨g,hg,_,hTrace⟩ := actual_stage_trace_eq_inward_derivative B m hf hNonneg hDensity hr L h
  let d (x : Ambient 3) := max 0 (fderiv ℝ g x (affineFaceNormal L))
  have hd : Continuous d := continuous_const.max
    (((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous)
  have hDom : closedBall z (r/8) ⊆ ball z (r/4) := closedBall_subset_ball (by linarith)
  have hSmall := ae_mono (Measure.restrict_mono hDom le_rfl) hTrace
  have hInt := (Real.continuous_mul_log.comp hd).continuousOn.integrableOn_compact (μ := stageSurfaceMeasure B m)
    (isCompact_closedBall z (r/8))
  apply hInt.congr
  filter_upwards [hSmall] with x hx
  change d x * Real.log (d x) = f x * Real.log (f x)
  rw [hx]

end
end ABG4.MixedHighStageTrace
