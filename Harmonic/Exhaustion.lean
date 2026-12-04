module

public import Harmonic.PathExit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# First-exit laws along an increasing union

Compactness of each path segment gives convergence of the first-exit clocks.
At finite exits this gives convergence of the stopped locations and weak
convergence of the exit laws under a fixed finite path measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

section Path

variable {E : Type*} [TopologicalSpace E]

theorem exitTime_mono_domain {s u : Set E} (hsu : s ⊆ u) (path : Path E) :
    exitTime s path ≤ exitTime u path := by
  classical
  by_cases h : (outsideTimes u path).Nonempty
  · have hsub : outsideTimes u path ⊆ outsideTimes s path :=
      fun _ ht hu ↦ ht (hsu hu)
    have hs : (outsideTimes s path).Nonempty := h.mono hsub
    rw [exitTime, exitTime, ite_eq_left hs, ite_eq_left h, ENNReal.coe_le_coe]
    exact csInf_le_csInf (OrderBot.bddBelow _) h hsub
  · simp [exitTime, h]

theorem exitTime_iUnion {domains : ℕ → Set E} (hOpen : ∀ j, IsOpen (domains j))
    (hMono : Monotone domains) (path : Path E) :
    exitTime (⋃ j, domains j) path = ⨆ j, exitTime (domains j) path := by
  refine le_antisymm ?_ (iSup_le fun j ↦ exitTime_mono_domain (subset_iUnion domains j) path)
  by_contra! h
  let upper : ℝ≥0∞ := ⨆ j, exitTime (domains j) path
  have htop : upper ≠ ⊤ := ne_top_of_lt h
  let t : Time := upper.toNNReal
  have ht : (t : ℝ≥0∞) = upper := ENNReal.coe_toNNReal htop
  have hIic : IsCompact (Iic t) := by
    have hEq : Iic t = Icc 0 t := by ext x; simp
    rw [hEq]
    exact isCompact_Icc
  have hCover : path '' Iic t ⊆ ⋃ j, domains j := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hout
    have hle := (exitTime_le_iff_exists (isOpen_iUnion hOpen) path t).mpr ⟨s, hs, hout⟩
    exact (not_le_of_gt h) (hle.trans_eq ht)
  obtain ⟨j, hj⟩ := (hIic.image path.continuous).elim_directed_cover domains hOpen hCover
    (fun i j ↦ ⟨max i j, hMono (le_max_left _ _), hMono (le_max_right _ _)⟩)
  have hle : exitTime (domains j) path ≤ (t : ℝ≥0∞) :=
    ht.symm ▸ le_iSup (fun j ↦ exitTime (domains j) path) j
  obtain ⟨s, hs, hout⟩ := (exitTime_le_iff_exists (hOpen j) path t).mp hle
  exact hout (hj ⟨s, hs, rfl⟩)

theorem tendsto_exitPoint_iUnion {domains : ℕ → Set E} (hOpen : ∀ j, IsOpen (domains j))
    (hMono : Monotone domains) (path : Path E) (hfinite : exitTime (⋃ j, domains j) path ≠ ⊤) :
    Tendsto (fun j ↦ exitPoint (domains j) path) atTop
      (𝓝 (exitPoint (⋃ j, domains j) path)) := by
  have hClock : Tendsto (fun j ↦ exitTime (domains j) path) atTop
      (𝓝 (exitTime (⋃ j, domains j) path)) := by
    rw [exitTime_iUnion hOpen hMono]
    exact tendsto_atTop_iSup fun _ _ hij ↦ exitTime_mono_domain (hMono hij) path
  exact path.continuous.continuousAt.tendsto.comp ((ENNReal.tendsto_toNNReal hfinite).comp hClock)

end Path

section Measure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem firstExitLaw_eq_map_of_ae_finiteExit (law : Measure (Path E)) (domain : Set E)
    (hfinite : ∀ᵐ path ∂law, exitTime domain path ≠ ⊤) :
    firstExitLaw domain law = law.map (exitPoint domain) := by
  rw [firstExitLaw, Measure.restrict_eq_self_of_ae_mem hfinite]

/-- Against every bounded continuous test function, the first-exit laws
converge along an increasing open exhaustion with almost-sure finite exit. -/
theorem tendsto_integral_firstExitLaw_iUnion {domains : ℕ → Set E} (hOpen : ∀ j, IsOpen (domains j))
    (hMono : Monotone domains) (law : Measure (Path E)) [IsFiniteMeasure law]
    (hfinite : ∀ᵐ path ∂law, exitTime (⋃ j, domains j) path ≠ ⊤)
    (test : BoundedContinuousFunction E ℝ) :
    Tendsto (fun j ↦ ∫ x, test x ∂firstExitLaw (domains j) law) atTop
      (𝓝 (∫ x, test x ∂firstExitLaw (⋃ j, domains j) law)) := by
  have hStage (j : ℕ) : ∀ᵐ path ∂law, exitTime (domains j) path ≠ ⊤ :=
    hfinite.mono fun path h ↦
      ne_top_of_le_ne_top h (exitTime_mono_domain (subset_iUnion domains j) path)
  have integralRepresentation (domain : Set E) (hD : IsOpen domain)
      (hDfinite : ∀ᵐ path ∂law, exitTime domain path ≠ ⊤) :
      (∫ x, test x ∂firstExitLaw domain law) = ∫ path, test (exitPoint domain path) ∂law := by
    rw [firstExitLaw_eq_map_of_ae_finiteExit law domain hDfinite]
    exact integral_map (measurable_exitPoint hD).aemeasurable
      test.continuous.measurable.aestronglyMeasurable
  simp only [integralRepresentation _ (hOpen _) (hStage _),
    integralRepresentation _ (isOpen_iUnion hOpen) hfinite]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖test‖)
  · intro j
    exact (test.continuous.measurable.comp (measurable_exitPoint (hOpen j))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j ↦ ae_of_all law fun path ↦ test.norm_coe_le_norm (exitPoint (domains j) path)
  · exact hfinite.mono fun path h ↦
      test.continuous.continuousAt.tendsto.comp (tendsto_exitPoint_iUnion hOpen hMono path h)

end Measure

end Harmonic
