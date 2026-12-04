module

public import ABG4.ReflectedKernel
public import Harmonic.FluxDoubling
public import Harmonic.PlanarBalance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-!
# Brownian potential correction at an outward site

Nested exit gives the correction from the actual old boundary trace.
A bounded inserted layer and a local half-ball comparison then control the
trace itself. The normalization divisor is independent of Brownian stopping.
-/

open Filter Harmonic MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Laplacian Topology

@[expose] public section

namespace ABG4.PhysicalPotentialCorrection

noncomputable section

variable {n : ℕ}

private theorem integral_and_integrable_nested {N : ℕ}
    {D E : Set (Ambient N)} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hFin : ∀ p, ∀ᵐ w ∂euclideanWiener N p, exitTime E w ≠ ⊤)
    (p : Ambient N) {f : Ambient N → ℝ} (hf : Integrable f (harmonicMeasure E p)) :
    Integrable (fun x ↦ ∫ y, f y ∂harmonicMeasure E x) (harmonicMeasure D p) ∧
      (∫ y, f y ∂harmonicMeasure E p) =
        ∫ x, (∫ y, f y ∂harmonicMeasure E x) ∂harmonicMeasure D p := by
  let κ := exitKernel hE
  let μ := harmonicMeasure D p
  let η := Kernel.const Unit μ
  have hEq : harmonicMeasure E p = (κ ∘ₖ η) () := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Kernel.comp_apply' κ η () hS, Kernel.const_apply]
    exact harmonicMeasure_nested_apply_of_ae_finite p hD hE hDE hFin hS
  have hComp : Integrable f ((κ ∘ₖ η) ()) := hEq ▸ hf
  refine ⟨?_, ?_⟩
  · simpa only [κ, exitKernel_apply, η, Kernel.const_apply, μ] using hComp.integral_comp
  · rw [hEq]
    simpa only [κ, exitKernel_apply, η, Kernel.const_apply, μ] using
      Kernel.integral_comp (η := κ) (κ := η) (a := ()) hComp

/-- A constant divisor sets the site normalization of the actual planar potential. -/
def normalizedPotential (D : Set (Ambient (n + 1))) (scale : ℝ) (p : Ambient (n + 1)) : ℝ :=
  planarFluxPotential D p / scale

theorem normalizedPotential_nonneg {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    {scale : ℝ} (hs : 0 ≤ scale) (p : Ambient (n + 1)) :
    0 ≤ normalizedPotential D scale p :=
  div_nonneg (planarFluxPotential_nonneg hD hUpper hLower p) hs

theorem normalizedPotential_eq_zero_of_notMem {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (scale : ℝ) {p : Ambient (n + 1)} (hp : p ∉ D) :
    normalizedPotential D scale p = 0 := by
  rw [normalizedPotential, planarFluxPotential_eq_zero_of_notMem hD hp, zero_div]

/-- Nested Brownian continuation gives the exact post-minus-pre correction
for the normalized actual profiles and integrability of its old exit trace. -/
theorem normalizedPotential_correction {D E : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpperD : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLowerE : ∀ y ∈ E, -H ≤ planarHeight y) (scale : ℝ) (p : Ambient (n + 1)) :
    Integrable (normalizedPotential E scale) (harmonicMeasure D p) ∧
      normalizedPotential E scale p - normalizedPotential D scale p =
        ∫ x, normalizedPotential E scale x ∂harmonicMeasure D p := by
  have hUpperE := hUpperD.trans hDE
  have hLowerD : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy ↦ hLowerE y (hDE hy)
  obtain ⟨hMeanInt, hMeanEq⟩ := integral_and_integrable_nested hD hE hDE
    (fun q ↦ planar_ae_finiteExit q hLowerE) p
    (integrable_planarHeight_harmonicMeasure hE hUpperE hLowerE p)
  have hHeightInt := integrable_planarHeight_harmonicMeasure hD hUpperD hLowerD p
  have hNewInt : Integrable (planarFluxPotential E) (harmonicMeasure D p) :=
    hHeightInt.sub (show Integrable (meanExitHeight E) (harmonicMeasure D p) from hMeanInt)
  refine ⟨hNewInt.div_const scale, ?_⟩
  have hBind : meanExitHeight E p =
      ∫ x, meanExitHeight E x ∂harmonicMeasure D p := hMeanEq
  simp only [normalizedPotential, planarFluxPotential, integral_div]
  rw [integral_sub hHeightInt (show Integrable (meanExitHeight E) (harmonicMeasure D p) from hMeanInt),
    ← hBind]
  change (planarHeight p - meanExitHeight E p) / scale -
    (planarHeight p - meanExitHeight D p) / scale =
      (meanExitHeight D p - meanExitHeight E p) / scale
  ring

/-- For an interior old pole, only the shared exit frontier swallowed by the
new domain contributes to the actual correction. -/
theorem normalizedPotential_correction_trace {D E : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpperD : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLowerE : ∀ y ∈ E, -H ≤ planarHeight y)
    (scale : ℝ) {p : Ambient (n + 1)} (hp : p ∈ D) :
    normalizedPotential E scale p - normalizedPotential D scale p =
      ∫ x in frontier D ∩ E, normalizedPotential E scale x ∂harmonicMeasure D p := by
  rw [(normalizedPotential_correction hD hE hDE hUpperD hLowerE scale p).2,
    ← integral_indicator (isClosed_frontier.measurableSet.inter hE.measurableSet)]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with x hx
  by_cases he : x ∈ E
  · have hxe : x ∈ frontier D ∩ E := ⟨hx, he⟩
    rw [indicator_of_mem hxe]
  · have hxe : x ∉ frontier D ∩ E := fun h ↦ he h.2
    rw [indicator_of_notMem hxe, normalizedPotential_eq_zero_of_notMem hE scale he]

/-- A uniform bound on the swallowed trace bounds the actual old-domain
correction by the same number. -/
theorem normalizedPotential_correction_bounds {D E : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpperD : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLowerE : ∀ y ∈ E, -H ≤ planarHeight y)
    {scale M : ℝ} (hs : 0 ≤ scale) (hM : 0 ≤ M)
    (hTrace : ∀ x ∈ frontier D ∩ E, normalizedPotential E scale x ≤ M)
    {p : Ambient (n + 1)} (hp : p ∈ D) :
    0 ≤ normalizedPotential E scale p - normalizedPotential D scale p ∧
      normalizedPotential E scale p - normalizedPotential D scale p ≤ M := by
  have hLowerD : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy ↦ hLowerE y (hDE hy)
  have : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit p hLowerD)
  obtain ⟨hInt, hEq⟩ := normalizedPotential_correction hD hE hDE hUpperD hLowerE scale p
  have hV₀ := normalizedPotential_nonneg hE (hUpperD.trans hDE) hLowerE hs
  refine ⟨hEq ▸ ?_, hEq ▸ ?_⟩
  · exact integral_nonneg hV₀
  · have hBound : ∀ᵐ x ∂harmonicMeasure D p, normalizedPotential E scale x ≤ M := by
      filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with x hx
      by_cases he : x ∈ E
      · exact hTrace x ⟨hx, he⟩
      · simpa only [normalizedPotential_eq_zero_of_notMem hE scale he] using hM
    have hCap := integral_mono_ae hInt (integrable_const M) hBound
    simpa only [integral_const, probReal_univ, one_smul] using hCap

private theorem normalizedPotential_stopped_mean {E W : Set (Ambient (n + 1))}
    (hE : IsOpen E) (hUpper : upperHalfSpace n ⊆ E) {H : ℝ}
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential E))
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hWE : W ⊆ E)
    (scale : ℝ) {p : Ambient (n + 1)} (hp : p ∈ W) :
    normalizedPotential E scale p =
      ∫ x, normalizedPotential E scale x ∂harmonicMeasure W p := by
  let q : Ambient (n + 1) := PiLp.single 2 (Fin.last n) (-H - 1)
  have hq : planarHeight q = -H - 1 := by simp [q, planarHeight]
  have hEc : Eᶜ.Nonempty := ⟨q, fun h ↦ by linarith [hLower q h]⟩
  have hV₀ := planarFluxPotential_nonneg hE hUpper hLower
  have hVD : ContDiffOn ℝ 3 (planarFluxPotential E) E :=
    (contDiffOn_planarFluxPotential hE hUpper hLower).of_le (by simp)
  have hLap : ∀ x ∈ E, (Δ (planarFluxPotential E)) x = 0 := fun x hx ↦
    (harmonicOnNhd_planarFluxPotential hE hUpper hLower x hx).2.eq_of_nhds
  simp only [normalizedPotential, integral_div]
  exact congrArg (fun x : ℝ ↦ x / scale)
    (integral_harmonicMeasure_eq_of_laplacian_zero_on (Nat.succ_pos n) hE hEc
      hW hWb hWE hp hCont hV₀ hVD hLap)

/-- The inserted open layer is capped by the same swallowed-frontier bound as
the old-domain correction. The only boundary points of the layer inside the
new domain are on the old frontier. -/
theorem normalizedPotential_inserted_le_trace {D E : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hE : IsOpen E)
    (hUpperE : upperHalfSpace n ⊆ E) {H : ℝ}
    (hLowerE : ∀ y ∈ E, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    {scale M : ℝ} (hs : 0 ≤ scale) (hM : 0 ≤ M)
    (hTrace : ∀ x ∈ frontier D ∩ E, normalizedPotential E scale x ≤ M)
    {p : Ambient (n + 1)} (hp : p ∈ E \ D) :
    normalizedPotential E scale p ≤ M := by
  by_cases hpCl : p ∈ closure D
  · exact hTrace p ⟨⟨hpCl, fun h ↦ hp.2 (interior_subset h)⟩, hp.1⟩
  let W := E ∩ (closure D)ᶜ
  have hW : IsOpen W := hE.inter isClosed_closure.isOpen_compl
  have hWE : W ⊆ E := inter_subset_left
  have hWb : Bornology.IsBounded W := hGraft.subset
    (fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 (subset_closure h)⟩)
  have hpW : p ∈ W := ⟨hp.1, hpCl⟩
  have hCl : closure W ⊆ Dᶜ := closure_minimal
    (fun _ hx h ↦ hx.2 (subset_closure h)) hD.isClosed_compl
  have : IsProbabilityMeasure (harmonicMeasure W p) :=
    harmonicMeasure_isProbabilityMeasure (Nat.succ_pos n) p hW hWb
  rw [normalizedPotential_stopped_mean hE hUpperE hLowerE hCont hW hWb hWE scale hpW]
  have hBound : ∀ᵐ x ∂harmonicMeasure W p, normalizedPotential E scale x ≤ M := by
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hW hpW)] with x hx
    by_cases he : x ∈ E
    · have hOut : x ∉ W := by simpa only [frontier, hW.interior_eq] using hx.2
      have hxD : x ∉ D := hCl hx.1
      have hxCl : x ∈ closure D := by by_contra hn; exact hOut ⟨he, hn⟩
      exact hTrace x ⟨⟨hxCl, fun hi ↦ hxD (interior_subset hi)⟩, he⟩
    · simpa only [normalizedPotential_eq_zero_of_notMem hE scale he] using hM
  have hInt := integral_mono_of_nonneg
    (Eventually.of_forall (normalizedPotential_nonneg hE hUpperE hLowerE hs))
    (integrable_const M) hBound
  simpa only [integral_const, probReal_univ, one_smul] using hInt

/-- A local comparison window bounds the potential by the cap probability
of its full comparison domain, even if only some of that cap is in the fluid. -/
theorem normalizedPotential_le_cap_mass {E W C : Set (Ambient (n + 1))}
    (hE : IsOpen E) (hUpper : upperHalfSpace n ⊆ E) {H : ℝ}
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential E))
    (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hC : MeasurableSet C) (hCOut : C ⊆ Wᶜ)
    (hCDisk : frontier W ∩ E ⊆ C)
    {scale A : ℝ} (hs : 0 ≤ scale) (hA : 0 ≤ A)
    (hCap : ∀ x ∈ C ∩ E, normalizedPotential E scale x ≤ A)
    {p : Ambient (n + 1)} (hp : p ∈ W ∩ E) :
    normalizedPotential E scale p ≤ A * (harmonicMeasure W p).real C := by
  let Z := W ∩ E
  let μ := harmonicMeasure Z p
  have hZ : IsOpen Z := hW.inter hE
  have hZb : Bornology.IsBounded Z := hWb.subset inter_subset_left
  have : IsProbabilityMeasure μ :=
    harmonicMeasure_isProbabilityMeasure (Nat.succ_pos n) p hZ hZb
  have : IsProbabilityMeasure (harmonicMeasure W p) :=
    harmonicMeasure_isProbabilityMeasure (Nat.succ_pos n) p hW hWb
  have hFront : frontier Z ∩ E ⊆ frontier W ∩ E := by
    rintro x ⟨hx, hxE⟩
    refine ⟨⟨closure_mono inter_subset_left hx.1, ?_⟩, hxE⟩
    intro hWx
    exact hx.2 ((hZ.interior_eq.symm ▸ ⟨interior_subset hWx, hxE⟩) : x ∈ interior Z)
  have hInd : Integrable (C.indicator (fun _ ↦ A)) μ := (integrable_const A).indicator hC
  have hAE : ∀ᵐ y ∂μ, normalizedPotential E scale y ≤ C.indicator (fun _ ↦ A) y := by
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hZ hp)] with x hx
    by_cases hxE : x ∈ E
    · have hxC := hCDisk (hFront ⟨hx, hxE⟩)
      rw [indicator_of_mem hxC]
      exact hCap x ⟨hxC, hxE⟩
    · rw [normalizedPotential_eq_zero_of_notMem hE scale hxE]
      exact indicator_nonneg (fun _ _ ↦ hA) x
  have hMono : μ C ≤ harmonicMeasure W p C :=
    harmonicMeasure_le_of_target_subset_compl p hZ hW inter_subset_left
      (fun y ↦ euclideanWiener_ae_finiteExit (Nat.succ_pos n) y hWb) hC hCOut
  calc
    normalizedPotential E scale p = ∫ x, normalizedPotential E scale x ∂μ :=
      normalizedPotential_stopped_mean hE hUpper hLower hCont hZ hZb inter_subset_right scale hp
    _ ≤ ∫ x, C.indicator (fun _ ↦ A) x ∂μ :=
      integral_mono_of_nonneg
        (Eventually.of_forall (normalizedPotential_nonneg hE hUpper hLower hs)) hInd hAE
    _ = A * μ.real C := by rw [integral_indicator_const _ hC, smul_eq_mul, mul_comm]
    _ ≤ A * (harmonicMeasure W p).real C :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hMono) hA

/-- Nonnegative supremum of the post-profile on the swallowed old frontier. -/
def traceBound (D E : Set (Ambient (n + 1))) (scale : ℝ) : ℝ :=
  sSup ({0} ∪ normalizedPotential E scale '' (frontier D ∩ E))

private theorem bddAbove_traceRange {D E : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hGraft : Bornology.IsBounded (E \ D))
    (hCont : Continuous (planarFluxPotential E)) (scale : ℝ) :
    BddAbove ({0} ∪ normalizedPotential E scale '' (frontier D ∩ E)) := by
  have hP : Bornology.IsBounded (frontier D ∩ E) :=
    hGraft.subset fun _ hy ↦ ⟨hy.2, by simpa only [frontier, hD.interior_eq] using hy.1.2⟩
  have hV : Continuous (normalizedPotential E scale) := hCont.div_const scale
  exact bddAbove_singleton.union
    ((hP.isCompact_closure.bddAbove_image hV.continuousOn).mono (image_mono subset_closure))

/-- The cap decomposition in the paper gives the sharp stated correction
bound from the normalized old cap bound (2) and the cap-mass bound
(32(2arepsilon)/(1/32)). Local cap geometry is supplied as explicit
boundary and mass hypotheses; all stochastic comparisons are for the actual
Brownian exit laws. -/
theorem traceBound_lt_two_pow_thirteen_eps
    {D E : Set (Ambient (n + 1))} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) {scale ε : ℝ}
    (hs : 0 < scale) (hε : 0 < ε) (hεsmall : ε < 1 / (2 : ℝ) ^ 12)
    (W C : Ambient (n + 1) → Set (Ambient (n + 1)))
    (hWindow : ∀ p ∈ frontier D ∩ E,
      IsOpen (W p) ∧ Bornology.IsBounded (W p) ∧ p ∈ W p ∧
      MeasurableSet (C p) ∧ C p ⊆ (W p)ᶜ ∧ frontier (W p) ∩ E ⊆ C p)
    (hOldCap : ∀ p ∈ frontier D ∩ E, ∀ y ∈ C p ∩ D, normalizedPotential D scale y ≤ 2)
    (hCapMass : ∀ p ∈ frontier D ∩ E,
      (harmonicMeasure (W p) p).real (C p) ≤ 32 * (2 * ε) / (1 / 32 : ℝ)) :
    0 ≤ traceBound D E scale ∧ traceBound D E scale < (2 : ℝ) ^ 13 * ε ∧
      (∀ p ∈ D, 0 ≤ normalizedPotential E scale p - normalizedPotential D scale p ∧
        normalizedPotential E scale p - normalizedPotential D scale p ≤ traceBound D E scale) ∧
      (∀ p ∈ E \ D, 0 ≤ normalizedPotential E scale p ∧
        normalizedPotential E scale p ≤ traceBound D E scale) := by
  let M := traceBound D E scale
  have hMbb := bddAbove_traceRange hD hGraft hCont scale
  have hM₀ : 0 ≤ M := le_csSup hMbb (Or.inl rfl)
  have hTrace (y : Ambient (n + 1)) (hy : y ∈ frontier D ∩ E) :
      normalizedPotential E scale y ≤ M := le_csSup hMbb (Or.inr ⟨y, hy, rfl⟩)
  have hUpperE := hUpper.trans hDE
  have hOld (p : Ambient (n + 1)) (hp : p ∈ D) :=
    normalizedPotential_correction_bounds hD hE hDE hUpper hLower hs.le hM₀ hTrace hp
  have hNew (p : Ambient (n + 1)) (hp : p ∈ E \ D) :=
    normalizedPotential_inserted_le_trace hD hE hUpperE hLower hCont hGraft hs.le hM₀ hTrace hp
  refine ⟨hM₀, ?_, hOld, fun p hp ↦
    ⟨normalizedPotential_nonneg hE hUpperE hLower hs.le p, hNew p hp⟩⟩
  have hCap (p : Ambient (n + 1)) (hp : p ∈ frontier D ∩ E)
      (y : Ambient (n + 1)) (hy : y ∈ C p ∩ E) :
      normalizedPotential E scale y ≤ M + 2 := by
    by_cases hyD : y ∈ D
    · have h1 := hOld y hyD
      have h2 := hOldCap p hp y ⟨hy.1, hyD⟩
      linarith [h1.2]
    · exact (hNew y ⟨hy.2, hyD⟩).trans (by linarith)
  have hPoint (p : Ambient (n + 1)) (hp : p ∈ frontier D ∩ E) :
      normalizedPotential E scale p ≤ (2 : ℝ) ^ 11 * ε * (M + 2) := by
    obtain ⟨hOp, hB, hIn, hC, hCOut, hDisk⟩ := hWindow p hp
    calc
      _ ≤ (M + 2) * (harmonicMeasure (W p) p).real (C p) :=
        normalizedPotential_le_cap_mass hE hUpperE hLower hCont hOp hB hC hCOut hDisk
          hs.le (by linarith) (hCap p hp) ⟨hIn, hp.2⟩
      _ ≤ (M + 2) * (32 * (2 * ε) / (1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCapMass p hp) (by linarith)
      _ = _ := by ring
  have hSelf : M ≤ (2 : ℝ) ^ 11 * ε * (M + 2) := by
    apply csSup_le (show ({0} ∪ normalizedPotential E scale '' (frontier D ∩ E)).Nonempty from
      ⟨0, Or.inl rfl⟩)
    intro y hy
    rcases hy with h | ⟨p, hp, rfl⟩
    · rw [mem_singleton_iff.mp h]
      positivity
    · exact hPoint p hp
  have hStrict : (2 : ℝ) ^ 11 * ε < 1 / 2 := by norm_num at hεsmall ⊢; linarith
  have hCase := mul_lt_mul_of_pos_right hStrict (show 0 < M + 2 by linarith)
  have hA := mul_lt_mul_of_pos_right hStrict (show 0 < (2 : ℝ) ^ 13 * ε by positivity)
  by_contra! h
  have hDiv : M * (1 - (2 : ℝ) ^ 11 * ε) ≤ 2 * (2 : ℝ) ^ 11 * ε := by nlinarith
  have hMul := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 - (2 : ℝ) ^ 11 * ε by linarith)
  nlinarith

section HalfBall

open ABG4.ReflectedKernel

/-- Half-ball based at a physical center and with an arbitrary plate normal. -/
def siteHalfBall (ν c : Ambient 3) (R : ℝ) : Set (Ambient 3) :=
  ball c R ∩ {x | 0 < plateHeight ν (x - c)}

/-- Open hemispherical part of the boundary of the comparison half-ball. -/
def siteHalfBallCap (ν c : Ambient 3) (R : ℝ) : Set (Ambient 3) :=
  sphere c R ∩ {x | 0 < plateHeight ν (x - c)}

/-- Flat part of the boundary of the comparison half-ball. -/
def siteHalfBallDisk (ν c : Ambient 3) (R : ℝ) : Set (Ambient 3) :=
  closedBall c R ∩ {x | plateHeight ν (x - c) = 0}

theorem isOpen_siteHalfBall (ν c : Ambient 3) (R : ℝ) : IsOpen (siteHalfBall ν c R) :=
  isOpen_ball.inter (isOpen_lt continuous_const ((plateHeight ν).continuous.comp (continuous_id.sub continuous_const)))

theorem isBounded_siteHalfBall (ν c : Ambient 3) (R : ℝ) : Bornology.IsBounded (siteHalfBall ν c R) :=
  isBounded_ball.subset inter_subset_left

theorem measurableSet_siteHalfBallCap (ν c : Ambient 3) (R : ℝ) :
    MeasurableSet (siteHalfBallCap ν c R) :=
  isClosed_sphere.measurableSet.inter (isOpen_lt continuous_const
    ((plateHeight ν).continuous.comp (continuous_id.sub continuous_const))).measurableSet

theorem siteHalfBallCap_subset_compl (ν c : Ambient 3) (R : ℝ) :
    siteHalfBallCap ν c R ⊆ (siteHalfBall ν c R)ᶜ := by
  rintro y ⟨hy, _⟩ ⟨hy', _⟩
  exact (mem_sphere.mp hy).not_lt (mem_ball.mp hy')

theorem frontier_siteHalfBall_subset (ν c : Ambient 3) (R : ℝ) :
    frontier (siteHalfBall ν c R) ⊆ siteHalfBallCap ν c R ∪ siteHalfBallDisk ν c R := by
  have hCl : closure (siteHalfBall ν c R) ⊆
      closedBall c R ∩ {x | 0 ≤ plateHeight ν (x - c)} := by
    apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, show 0 ≤ plateHeight ν (x - c) from le_of_lt hx.2⟩
    · exact isClosed_closedBall.inter
        (isClosed_le continuous_const ((plateHeight ν).continuous.comp (continuous_id.sub continuous_const)))
  intro x hx
  have hxC := hCl hx.1
  rcases (show 0 ≤ plateHeight ν (x - c) from hxC.2).eq_or_lt with he | hpos
  · exact Or.inr ⟨hxC.1, he.symm⟩
  · apply Or.inl
    refine ⟨mem_sphere.mpr (le_antisymm (mem_closedBall.mp hxC.1) ?_), hpos⟩
    by_contra! hlt
    exact hx.2 (((isOpen_siteHalfBall ν c R).interior_eq).symm ▸
      (show x ∈ siteHalfBall ν c R from ⟨mem_ball.mpr hlt, hpos⟩))

theorem axis_mem_siteHalfBall {ν : Ambient 3} (hν : ‖ν‖ = 1) (c : Ambient 3)
    {h R : ℝ} (hh : 0 < h) (hhR : h < R) :
    c + h • ν ∈ siteHalfBall ν c R := by
  have hC : c + h • ν - c = h • ν := add_sub_cancel_left c _
  refine ⟨mem_ball.mpr ?_, ?_⟩
  · rwa [dist_eq_norm, hC, norm_smul, Real.norm_of_nonneg hh.le, hν, mul_one]
  · change 0 < plateHeight ν (c + h • ν - c)
    rw [hC, map_smul, plateHeight_apply, real_inner_self_eq_norm_sq, hν, one_pow, smul_eq_mul, mul_one]
    exact hh

/-- Actual Brownian cap probability for the translated axial comparison window. -/
theorem harmonicMeasure_siteHalfBall_cap_axis_le {ν : Ambient 3} (hν : ‖ν‖ = 1)
    (c : Ambient 3) {h R : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R / 2) :
    (harmonicMeasure (siteHalfBall ν c R) (c + h • ν)).real (siteHalfBallCap ν c R) ≤
      32 * h / R :=
  harmonicMeasure_translatedHalfBall_cap_axis_le c hR hh hhR hν

private theorem comparison_window_norm_le {ν o p y : Ambient 3} (hν : ‖ν‖ = 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεsmall : ε < 1 / (2 : ℝ) ^ 12)
    (hp : ‖p - o‖ ≤ (355 / 1000 : ℝ) * t)
    (hy : y ∈ closedBall (p - (2 * ε * t) • ν) (t / 32)) :
    ‖y - o‖ ≤ (39 / 100 : ℝ) * t := by
  let c := p - (2 * ε * t) • ν
  have h1 : ‖y - c‖ ≤ t / 32 := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hy
  have h2 : ‖c - p‖ = 2 * ε * t := by
    rw [show c - p = -((2 * ε * t) • ν) by dsimp [c]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hν, mul_one]
  have h3 : ‖y - p‖ ≤ ‖y - c‖ + ‖c - p‖ := by
    rw [show y - p = (y - c) + (c - p) by abel]
    exact norm_add_le _ _
  have h4 : ‖y - o‖ ≤ ‖y - p‖ + ‖p - o‖ := by
    rw [show y - o = (y - p) + (p - o) by abel]
    exact norm_add_le _ _
  have hSmall := mul_lt_mul_of_pos_right hεsmall ht
  norm_num at hSmall
  linarith

private theorem comparison_window_height {ν o p y : Ambient 3} (hν : ‖ν‖ = 1)
    (h : ℝ) (hp : plateHeight ν (p - o) = 0) :
    plateHeight ν (y - o) = plateHeight ν (y - (p - h • ν)) - h := by
  have hUnit : plateHeight ν ν = 1 := by rw [plateHeight_apply, real_inner_self_eq_norm_sq, hν, one_pow]
  rw [show y - o = (y - (p - h • ν)) + (p - o) - h • ν by abel,
    map_sub, map_add, hp, map_smul, hUnit, smul_eq_mul, mul_one, add_zero]

/-- The paper's (2^{13}arepsilon) correction estimate with the actual
translated comparison half-balls. Width (t) rescales their depth and radius;
the old flat-ball profile has the stated central normalization. The cap mass
and the old cap value bound are obtained from the reflected Poisson theorems. -/
theorem traceBound_lt_two_pow_thirteen_eps_of_site
    {D E : Set (Ambient 3)} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o ν : Ambient 3) (hν : ‖ν‖ = 1) {t scale ε : ℝ}
    (ht : 0 < t) (hs : 0 < scale) (hε : 0 < ε) (hεsmall : ε < 1 / (2 : ℝ) ^ 12)
    (hTraceGeometry : ∀ p ∈ frontier D ∩ E,
      ‖p - o‖ ≤ (355 / 1000 : ℝ) * t ∧ plateHeight ν (p - o) = 0)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74 / 100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight ν (y - o)))
    (hDepth : ∀ y ∈ E, ‖y - o‖ ≤ (39 / 100 : ℝ) * t →
      -(2 * ε * t) < plateHeight ν (y - o))
    {u : Ambient 3 → ℝ} (hu : Continuous u) (hu₀ : ∀ y, 0 ≤ u y)
    (hZero : ∀ y, plateHeight ν y = 0 → u y = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y}))
    (hLap : ∀ y ∈ ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y}, (Δ u) y = 0)
    (hNormalize : HasDerivAt (fun z : ℝ ↦
      oddHalfBallData (plateReflection ν) (plateHeight ν) u (z • ν)) 1 0)
    (hMatch : ∀ y, ‖y‖ ≤ 74 / 100 → u y = normalizedPotential D scale (o + t • y)) :
    0 ≤ traceBound D E scale ∧ traceBound D E scale < (2 : ℝ) ^ 13 * ε ∧
      (∀ p ∈ D, 0 ≤ normalizedPotential E scale p - normalizedPotential D scale p ∧
        normalizedPotential E scale p - normalizedPotential D scale p ≤ traceBound D E scale) ∧
      (∀ p ∈ E \ D, 0 ≤ normalizedPotential E scale p ∧
        normalizedPotential E scale p ≤ traceBound D E scale) := by
  let h : ℝ := 2 * ε * t
  let c := fun p : Ambient 3 ↦ p - h • ν
  let R : ℝ := t / 32
  have hR : 0 < R := by dsimp [R]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hhR : h ≤ R / 2 := by
    have hSmall := mul_lt_mul_of_pos_right hεsmall ht
    dsimp [h, R]
    norm_num at hSmall
    linarith
  let W := fun p : Ambient 3 ↦ siteHalfBall ν (c p) R
  let C := fun p : Ambient 3 ↦ siteHalfBallCap ν (c p) R
  have hWindow : ∀ p ∈ frontier D ∩ E, IsOpen (W p) ∧ Bornology.IsBounded (W p) ∧
      p ∈ W p ∧ MeasurableSet (C p) ∧ C p ⊆ (W p)ᶜ ∧ frontier (W p) ∩ E ⊆ C p := by
    intro p hp
    have hc : c p + h • ν = p := sub_add_cancel p _
    refine ⟨isOpen_siteHalfBall _ _ _, isBounded_siteHalfBall _ _ _, ?_,
      measurableSet_siteHalfBallCap _ _ _, siteHalfBallCap_subset_compl _ _ _, ?_⟩
    · simpa only [hc] using axis_mem_siteHalfBall hν (c p) hh (show h < R by linarith)
    · rintro y ⟨hy, hyE⟩
      rcases frontier_siteHalfBall_subset ν (c p) R hy with hyC | hyDisk
      · exact hyC
      · obtain ⟨hpNorm, hpPlane⟩ := hTraceGeometry p hp
        have hNear := comparison_window_norm_le hν ht hε.le hεsmall hpNorm hyDisk.1
        have hgt := hDepth y hyE hNear
        have hPlate : plateHeight ν (y - c p) = 0 := hyDisk.2
        rw [comparison_window_height hν h hpPlane, show plateHeight ν (y - (p - h • ν)) = 0
          from hPlate, zero_sub] at hgt
        exact (lt_irrefl _ hgt).elim
  have hOldCap : ∀ p ∈ frontier D ∩ E, ∀ y ∈ C p ∩ D,
      normalizedPotential D scale y ≤ 2 := by
    rintro p hp y ⟨hy, hyD⟩
    obtain ⟨hpNorm, hpPlane⟩ := hTraceGeometry p hp
    have hNear := comparison_window_norm_le hν ht hε.le hεsmall hpNorm
      (sphere_subset_closedBall hy.1)
    have hNear' : ‖y - o‖ ≤ (74 / 100 : ℝ) * t := by linarith
    have hPos : 0 < plateHeight ν (y - o) := (hOldGeometry y hNear').1 hyD
    have hHeight : plateHeight ν (y - o) ≤ t / 32 := by
      have hHp : plateHeight ν (y - c p) ≤ R := by
        rw [plateHeight_apply]
        calc
          _ ≤ ‖y - c p‖ * ‖ν‖ := real_inner_le_norm _ _
          _ = R := by rw [hν, mul_one, ← dist_eq_norm, mem_sphere.mp hy.1]
      rw [comparison_window_height hν h hpPlane]
      exact (sub_le_self _ hh.le).trans hHp
    let Y : Ambient 3 := t⁻¹ • (y - o)
    have htY : t • Y = y - o := by
      dsimp [Y]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hYnorm : ‖Y‖ ≤ 39 / 100 := by
      have hEq : t * ‖Y‖ = ‖y - o‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg ht.le] using congrArg norm htY
      have hMul : ‖Y‖ * t ≤ (39 / 100 : ℝ) * t := by rwa [mul_comm ‖Y‖ t, hEq]
      exact le_of_mul_le_mul_right hMul ht
    have hYHeight : t * plateHeight ν Y = plateHeight ν (y - o) := by
      simpa only [map_smul, smul_eq_mul] using congrArg (plateHeight ν) htY
    have hpY : 0 ≤ plateHeight ν Y := by
      by_contra! hNeg
      have hNeg' := mul_neg_of_pos_of_neg ht hNeg
      linarith
    have hpY' : plateHeight ν Y ≤ 1 / 32 := by
      have hMul : plateHeight ν Y * t ≤ (1 / 32 : ℝ) * t := by
        rw [mul_comm (plateHeight ν Y) t, hYHeight, mul_comm]
        simpa only [div_eq_mul_inv, one_mul] using hHeight
      exact le_of_mul_le_mul_right hMul ht
    have hBound := halfBallProfile_le_two_at_39_100 hν hu hu₀ hZero hC hLap hNormalize hYnorm hpY hpY'
    have hBack : o + t • Y = y := by rw [htY]; abel
    rw [hMatch Y (hYnorm.trans (by norm_num)), hBack] at hBound
    exact hBound
  refine traceBound_lt_two_pow_thirteen_eps hD hE hDE hUpper hLower hCont hGraft hs hε hεsmall
    W C hWindow hOldCap (fun p hp ↦ ?_)
  have hc : c p + h • ν = p := sub_add_cancel p _
  have hCap := harmonicMeasure_siteHalfBall_cap_axis_le hν (c p) hR hh hhR
  rw [hc] at hCap
  calc
    _ ≤ 32 * h / R := hCap
    _ = 32 * (2 * ε) / (1 / 32 : ℝ) := by
      dsimp [h, R]
      field_simp [ht.ne']

private theorem laplacian_comp_site_dilation {N : ℕ} {f : Ambient N → ℝ}
    (o y : Ambient N) {t : ℝ} (ht : t ≠ 0) :
    (Δ (fun x : Ambient N ↦ f (o + t • x))) y = t ^ 2 * (Δ f) (o + t • y) := by
  let e : Ambient N ≃L[ℝ] Ambient N := (LinearEquiv.smulOfNeZero ℝ (Ambient N) t ht).toContinuousLinearEquiv
  let g := fun x : Ambient N ↦ f (o + x)
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  change (Δ (g ∘ e)) y = t ^ 2 * (Δ f) (o + e y)
  have heq := e.iteratedFDerivWithin_comp_right g
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set (Ambient N))) (mem_univ (e y)) 2
  have hF : iteratedFDeriv ℝ 2 (g ∘ e) y =
      (iteratedFDeriv ℝ 2 f (o + e y)).compContinuousLinearMap
        (fun _ : Fin 2 ↦ e.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ, g, iteratedFDeriv_comp_add_left] using heq
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ e) b,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  dsimp only
  rw [hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 f (o + e y) (fun j ↦ t • (![b i, b i] : Fin 2 → Ambient N) j) =
    t ^ 2 * iteratedFDeriv ℝ 2 f (o + e y) ![b i, b i]
  simp [ContinuousMultilinearMap.map_smul_univ, pow_two]

private theorem laplacian_normalizedPotential {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (scale : ℝ) {y : Ambient (n + 1)} (hy : y ∈ D) :
    (Δ (normalizedPotential D scale)) y = 0 := by
  have h := harmonicOnNhd_planarFluxPotential hD hUpper hLower y hy
  have he : normalizedPotential D scale = scale⁻¹ • planarFluxPotential D := by
    funext x
    simp [normalizedPotential, div_eq_mul_inv, mul_comm]
  rw [he, InnerProductSpace.laplacian_smul _ h.1, h.2.eq_of_nhds]
  simp only [Pi.zero_apply, smul_zero]

/-- Radial projection onto the closed flat reference ball of radius `.74`. -/
def flatBallProjection (y : Ambient 3) : Ambient 3 :=
  ((74 / 100 : ℝ) / max (74 / 100 : ℝ) ‖y‖) • y

private theorem continuous_flatBallProjection : Continuous flatBallProjection := by
  have hP : ∀ y : Ambient 3, max (74 / 100 : ℝ) ‖y‖ ≠ 0 := fun _ ↦
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 74 / 100) (le_max_left _ _)).ne'
  exact (continuous_const.div (continuous_const.max continuous_norm) hP).smul continuous_id

private theorem flatBallProjection_eq_self {y : Ambient 3} (hy : ‖y‖ ≤ 74 / 100) :
    flatBallProjection y = y := by
  simp [flatBallProjection, max_eq_left hy]

private theorem norm_flatBallProjection_le (y : Ambient 3) :
    ‖flatBallProjection y‖ ≤ 74 / 100 := by
  let R : ℝ := 74 / 100
  have hR : 0 < R := by norm_num [R]
  have hDen : 0 < max R ‖y‖ := hR.trans_le (le_max_left _ _)
  change ‖(R / max R ‖y‖) • y‖ ≤ R
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hDen.le), div_mul_eq_mul_div,
    div_le_iff₀ hDen]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

/-- The canonical flat-ball old profile, extended continuously by radial
projection to its boundary sphere. It agrees with the rescaled old Brownian
potential throughout the closed flat ball. -/
def oldSiteProfile (D : Set (Ambient 3)) (o : Ambient 3) (t scale : ℝ) (y : Ambient 3) : ℝ :=
  normalizedPotential D scale (o + t • flatBallProjection y)

theorem oldSiteProfile_eq_of_norm_le {D : Set (Ambient 3)} {o : Ambient 3} {t scale : ℝ}
    {y : Ambient 3} (hy : ‖y‖ ≤ 74 / 100) :
    oldSiteProfile D o t scale y = normalizedPotential D scale (o + t • y) := by
  rw [oldSiteProfile, flatBallProjection_eq_self hy]

private theorem oldSiteProfile_flat_data {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ y ∈ D, -H ≤ planarHeight y)
    (hCont : Continuous (planarFluxPotential D)) {o ν : Ambient 3} {t scale : ℝ}
    (ht : 0 < t) (hs : 0 < scale)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74 / 100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight ν (y - o))) :
    Continuous (oldSiteProfile D o t scale) ∧
      (∀ y, 0 ≤ oldSiteProfile D o t scale y) ∧
      (∀ y, plateHeight ν y = 0 → oldSiteProfile D o t scale y = 0) ∧
      ContDiffOn ℝ 3 (oldSiteProfile D o t scale) (ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y}) ∧
      (∀ y ∈ ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y},
        (Δ (oldSiteProfile D o t scale)) y = 0) := by
  let Q : Set (Ambient 3) := ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y}
  let L := fun y : Ambient 3 ↦ o + t • y
  have hL : ContDiff ℝ 3 L := by dsimp [L]; fun_prop
  have hContV : Continuous (normalizedPotential D scale) := hCont.div_const scale
  have htNorm {y : Ambient 3} (hy : ‖y‖ ≤ 74 / 100) :
      ‖L y - o‖ ≤ (74 / 100 : ℝ) * t := by
    dsimp [L]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_comm (74 / 100 : ℝ) t]
    exact mul_le_mul_of_nonneg_left hy ht.le
  have htHeight (y : Ambient 3) : plateHeight ν (L y - o) = t * plateHeight ν y := by
    dsimp [L]
    rw [add_sub_cancel_left, map_smul, smul_eq_mul]
  have hMap : MapsTo L Q D := by
    rintro y ⟨hy, hpos⟩
    have hy' : ‖y‖ ≤ 74 / 100 := by
      simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hy).le
    exact (hOldGeometry _ (htNorm hy')).2 (by
      rw [htHeight]
      exact mul_pos ht hpos)
  have hQ : IsOpen Q := isOpen_ball.inter (isOpen_lt continuous_const (plateHeight ν).continuous)
  have hMatch : EqOn (oldSiteProfile D o t scale) (normalizedPotential D scale ∘ L) Q := by
    rintro y ⟨hy, _⟩
    exact oldSiteProfile_eq_of_norm_le (by
      simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hy).le)
  refine ⟨hContV.comp (continuous_const.add (continuous_flatBallProjection.const_smul t)),
    fun y ↦ normalizedPotential_nonneg hD hUpper hLower hs.le _, ?_, ?_, ?_⟩
  · intro y hy
    apply normalizedPotential_eq_zero_of_notMem hD scale
    have hPlate : plateHeight ν (flatBallProjection y) = 0 := by
      simp [flatBallProjection, map_smul, hy]
    exact fun hIn ↦ (lt_irrefl (0 : ℝ)) (by
      simpa only [htHeight, hPlate, mul_zero] using
        (hOldGeometry (L (flatBallProjection y)) (htNorm (norm_flatBallProjection_le y))).1 hIn)
  · have hV : ContDiffOn ℝ 3 (normalizedPotential D scale) D :=
      ((contDiffOn_planarFluxPotential hD hUpper hLower).of_le (by simp)).div_const scale
    exact (hV.comp hL.contDiffOn hMap).congr hMatch
  · intro y hy
    have hN : ∀ᶠ x in 𝓝 y, x ∈ Q := hQ.mem_nhds hy
    change (Δ (oldSiteProfile D o t scale)) y = 0
    rw [(InnerProductSpace.laplacian_congr_nhds (hN.mono hMatch)).eq_of_nhds]
    change (Δ (fun x ↦ normalizedPotential D scale (o + t • x))) y = 0
    rw [laplacian_comp_site_dilation o y ht.ne',
      laplacian_normalizedPotential hD hUpper hLower scale (hMap hy), mul_zero]

private theorem oldSiteProfile_normalizes_of_rightDerivative {D : Set (Ambient 3)}
    {o ν : Ambient 3} (hν : ‖ν‖ = 1) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (hRight : HasDerivWithinAt (fun z : ℝ ↦ planarFluxPotential D (o + z • ν)) lam (Ici 0) 0)
    (hu : Continuous (oldSiteProfile D o t (t * lam)))
    (hu₀ : ∀ y, 0 ≤ oldSiteProfile D o t (t * lam) y)
    (hZero : ∀ y, plateHeight ν y = 0 → oldSiteProfile D o t (t * lam) y = 0)
    (hC : ContDiffOn ℝ 3 (oldSiteProfile D o t (t * lam))
      (ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y}))
    (hLap : ∀ y ∈ ball 0 (74 / 100) ∩ {y | 0 < plateHeight ν y},
      (Δ (oldSiteProfile D o t (t * lam))) y = 0) :
    HasDerivAt (fun z : ℝ ↦
      oddHalfBallData (plateReflection ν) (plateHeight ν) (oldSiteProfile D o t (t * lam)) (z • ν))
      1 0 := by
  let R : ℝ := 74 / 100
  let g := oddHalfBallData (plateReflection ν) (plateHeight ν) (oldSiteProfile D o t (t * lam))
  let G : ℝ → ℝ := fun z ↦ g (z • ν)
  have hR : 0 < R := by norm_num [R]
  have hG : DifferentiableAt ℝ G 0 := by
    have hSmooth := (harmonicOnNhd_contDiffOn_oddHalfBallData hR hν hu hu₀ hZero hC hLap).2
    have hAt : ContDiffAt ℝ ∞ g (0 : Ambient 3) :=
      (hSmooth _ (mem_ball_self hR)).contDiffAt (ball_mem_nhds _ hR)
    have hAt' : ContDiffAt ℝ ∞ g ((0 : ℝ) • ν) := by rwa [zero_smul]
    have hAxis : ContDiffAt ℝ ∞ (fun z : ℝ ↦ z • ν) 0 := by fun_prop
    exact (hAt'.comp 0 hAxis).differentiableAt (by simp)
  have hT : HasDerivWithinAt (fun z : ℝ ↦ t * z) t (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).hasDerivWithinAt (s := Ici 0)
  have hMap : MapsTo (fun z : ℝ ↦ t * z) (Ici 0) (Ici 0) :=
    fun _ hz ↦ mul_nonneg ht.le hz
  have hScaled := (hRight.comp_of_eq 0 hT hMap (by simp)).div_const (t * lam)
  have hScaled' : HasDerivWithinAt (fun z : ℝ ↦ planarFluxPotential D (o + (t * z) • ν) / (t * lam))
      1 (Ici 0) 0 := by
    have hCoeff : lam * t / (t * lam) = 1 := by rw [mul_comm lam t, div_self (mul_ne_zero ht.ne' hlam.ne')]
    rw [hCoeff] at hScaled
    exact hScaled
  have hEq (z : ℝ) (hz : z ∈ Icc (0 : ℝ) R) :
      G z = planarFluxPotential D (o + (t * z) • ν) / (t * lam) := by
    have hz₀ : 0 ≤ z := hz.1
    have hzn : ‖z • ν‖ ≤ 74 / 100 := by
      rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hz₀]
      exact hz.2
    have hν₀ : 0 ≤ plateHeight ν (z • ν) := by
      rw [map_smul, smul_eq_mul, plateHeight_apply, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      exact hz₀
    change g (z • ν) = _
    rw [show g (z • ν) = oldSiteProfile D o t (t * lam) (z • ν) from ite_eq_left hν₀,
      oldSiteProfile_eq_of_norm_le hzn, normalizedPotential, smul_smul]
  have hW : HasDerivWithinAt G 1 (Icc 0 R) 0 :=
    (hScaled'.mono Icc_subset_Ici_self).congr hEq (hEq 0 ⟨le_rfl, hR.le⟩)
  have huDiff := uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩
  exact hG.hasDerivAt.congr_deriv (by rw [← hG.derivWithin huDiff, hW.derivWithin huDiff])


/-- In a connected outward domain the physical old central inward derivative
exists and is strictly positive. Positivity follows from the reflected kernel
upper bound at an interior axial point with positive profile value. -/
theorem exists_positive_physical_inwardDerivative {D : Set (Ambient 3)}
    (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hContD : Continuous (planarFluxPotential D))
    (o ν : Ambient 3) (hν : ‖ν‖ = 1) {t : ℝ} (ht : 0 < t)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74 / 100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight ν (y - o))) :
    ∃ lam : ℝ, 0 < lam ∧
      HasDerivWithinAt (fun z : ℝ ↦ planarFluxPotential D (o + z • ν)) lam (Ici 0) 0 := by
  let R : ℝ := 74 / 100
  let u := oldSiteProfile D o t 1
  let G : ℝ → ℝ := fun z ↦ oddHalfBallData (plateReflection ν) (plateHeight ν) u (z • ν)
  have hR : 0 < R := by norm_num [R]
  obtain ⟨hu, hu₀, hZero, hC, hLap⟩ := oldSiteProfile_flat_data hD hUpper hLower hContD
    ht (show (0 : ℝ) < 1 by norm_num) hOldGeometry
  let L : ℝ := ∫ ξ in upperHemisphere ν, reflectedNormalWeight R ν u ξ ∂unitSphereProbability 3
  have hG : HasDerivAt G L 0 := by
    have hd := hasDerivAt_oddHalfBallData_normal hR hν hu hu₀ hZero hC hLap
      (x := 0) (map_zero _) (mem_ball_self hR)
    simpa only [zero_add, smul_zero, platePoissonNormalKernel_zero, mul_one, G, L] using hd
  let y : Ambient 3 := (R / 2) • ν
  have hNorm : ‖y‖ = R / 2 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hν, mul_one]
  have hY : y ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right, hNorm]
    linarith
  have hνself : plateHeight ν ν = 1 := by
    rw [plateHeight_apply, real_inner_self_eq_norm_sq, hν, one_pow]
  have hHeight : plateHeight ν y = R / 2 := by dsimp [y]; rw [map_smul, hνself, smul_eq_mul, mul_one]
  have hHeightPos : 0 < plateHeight ν y := by rw [hHeight]; positivity
  have hAxis : o + t • y ∈ D := by
    apply (hOldGeometry _ ?_).2
    · rw [add_sub_cancel_left, map_smul, smul_eq_mul]
      exact mul_pos ht hHeightPos
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hNorm, mul_comm R t]
      exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have hVal : 0 < u y := by
    have hsmall : ‖y‖ ≤ 74 / 100 := by rw [hNorm]; dsimp [R]; norm_num
    change 0 < oldSiteProfile D o t 1 y
    rw [oldSiteProfile_eq_of_norm_le hsmall, normalizedPotential, div_one]
    exact planarFluxPotential_pos hD hConn hUpper hLower hAxis
  have hRatio : ‖y‖ / R ≤ (1 / 2 : ℝ) := by
    rw [hNorm, div_le_iff₀ hR]
    ring_nf
    exact le_rfl
  have hRep := oddHalfBallData_eq_reflectedBallPoissonIntegral hR hν hu hu₀ hZero hC hLap hY
  rw [oddHalfBallData, ite_eq_left hHeightPos.le] at hRep
  have hBound := (reflectedBallPoissonIntegral_height_bounds hR hν hRatio
    (by norm_num) hHeightPos hu hu₀).2
  rw [← hRep] at hBound
  have hL : 0 < L := by
    by_contra! hBad
    have hCoeff : 0 ≤ (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) ^ 4 := by norm_num
    exact (lt_irrefl (0 : ℝ)) ((div_pos hVal hHeightPos).trans_le
      (hBound.trans (mul_nonpos_of_nonneg_of_nonpos hCoeff hBad)))
  refine ⟨L / t, div_pos hL ht, ?_⟩
  have hScale : HasDerivAt (fun s : ℝ ↦ s / t) (1 / t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const t)
  have hPhys : HasDerivAt (fun s : ℝ ↦ G (s / t)) (L / t) 0 := by
    change HasDerivAt (G ∘ fun s : ℝ ↦ s / t) (L / t) 0
    simpa only [div_eq_mul_inv, one_mul] using hG.comp_of_eq 0 hScale (by simp)
  have hEq : (fun s : ℝ ↦ planarFluxPotential D (o + s • ν))
      =ᶠ[𝓝[Ici 0] 0] (fun s ↦ G (s / t)) := by
    have hLarge : Iio (t * R) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (mul_pos ht hR)
    filter_upwards [nhdsWithin_le_nhds hLarge, self_mem_nhdsWithin] with s hs hs₀
    have hsNN : 0 ≤ s := mem_Ici.mp hs₀
    have hUnitBound : 0 ≤ s / t := div_nonneg hsNN ht.le
    have hSphere : ‖(s / t) • ν‖ ≤ 74 / 100 := by
      rw [norm_smul, Real.norm_of_nonneg hUnitBound, hν, mul_one]
      have hlt : s < (74 / 100 : ℝ) * t := by
        rw [mul_comm]
        exact mem_Iio.mp hs
      exact ((div_lt_iff₀ ht).2 hlt).le
    have hYHeight : 0 ≤ plateHeight ν ((s / t) • ν) := by
      rw [map_smul, hνself, smul_eq_mul, mul_one]
      exact hUnitBound
    have hCancel : t * (s / t) = s := by field_simp [ht.ne']
    change planarFluxPotential D (o + s • ν) =
      oddHalfBallData (plateReflection ν) (plateHeight ν) u ((s / t) • ν)
    rw [oddHalfBallData, ite_eq_left hYHeight]
    change _ = oldSiteProfile D o t 1 ((s / t) • ν)
    rw [oldSiteProfile_eq_of_norm_le hSphere, normalizedPotential, div_one, smul_smul, hCancel]
  exact hPhys.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq self_mem_Ici

/-- The physical site correction for the canonical normalized pre/post
Brownian potentials. The inward physical derivative (lambda>0) on the
old half-ball sets the divisor (tlambda); no auxiliary matching profile
or cap probability assumption is needed. -/
theorem traceBound_lt_two_pow_thirteen_eps_of_physical_site
    {D E : Set (Ambient 3)} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    (o ν : Ambient 3) (hν : ‖ν‖ = 1) {t lam ε : ℝ}
    (ht : 0 < t) (hlam : 0 < lam) (hε : 0 < ε) (hεsmall : ε < 1 / (2 : ℝ) ^ 12)
    (hTraceGeometry : ∀ p ∈ frontier D ∩ E,
      ‖p - o‖ ≤ (355 / 1000 : ℝ) * t ∧ plateHeight ν (p - o) = 0)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74 / 100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight ν (y - o)))
    (hDepth : ∀ y ∈ E, ‖y - o‖ ≤ (39 / 100 : ℝ) * t →
      -(2 * ε * t) < plateHeight ν (y - o))
    (hRight : HasDerivWithinAt (fun z : ℝ ↦ planarFluxPotential D (o + z • ν)) lam (Ici 0) 0) :
    0 ≤ traceBound D E (t * lam) ∧ traceBound D E (t * lam) < (2 : ℝ) ^ 13 * ε ∧
      (∀ p ∈ D, 0 ≤ normalizedPotential E (t * lam) p - normalizedPotential D (t * lam) p ∧
        normalizedPotential E (t * lam) p - normalizedPotential D (t * lam) p ≤ traceBound D E (t * lam)) ∧
      (∀ p ∈ E \ D, 0 ≤ normalizedPotential E (t * lam) p ∧
        normalizedPotential E (t * lam) p ≤ traceBound D E (t * lam)) := by
  have hs : 0 < t * lam := mul_pos ht hlam
  obtain ⟨hu, hu₀, hZero, hC, hLap⟩ := oldSiteProfile_flat_data hD hUpper
    (fun y hy ↦ hLower y (hDE hy)) hContD ht hs hOldGeometry
  exact traceBound_lt_two_pow_thirteen_eps_of_site hD hE hDE hUpper hLower hContE hGraft o ν hν
    ht hs hε hεsmall hTraceGeometry hOldGeometry hDepth hu hu₀ hZero hC hLap
    (oldSiteProfile_normalizes_of_rightDerivative hν ht hlam hRight hu hu₀ hZero hC hLap)
    (fun _ hy ↦ oldSiteProfile_eq_of_norm_le hy)

end HalfBall

end

end ABG4.PhysicalPotentialCorrection
