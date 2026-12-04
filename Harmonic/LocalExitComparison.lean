module

public import Harmonic.NestedExit
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local zero-set comparison for Brownian exit

An exit endpoint lying in an open window admits a rational time just before
the exit, after which the path leaves the intersection of the original domain
and the window at the same point. The deterministic-time Markov law makes the
corresponding continuation event null when every local pole gives it zero mass.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

noncomputable section

/-- The original path from the given time onward, with that time as its new origin. -/
def continuationAt {n : ℕ} (s : Time) (γ : Path (Ambient n)) : Path (Ambient n) :=
  translatePath (γ s) (futurePath s γ)

@[simp] theorem continuationAt_apply {n : ℕ} (s t : Time) (γ : Path (Ambient n)) :
    continuationAt s γ t = γ (s + t) := by
  simp only [continuationAt, translatePath_apply, futurePath_apply]
  abel

private lemma before_exit_mem {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    (γ : Path (Ambient n)) {s : Time} (hs : (s : ℝ≥0∞) < exitTime U γ) : γ s ∈ U := by
  by_contra hout
  exact (not_le_of_gt hs) ((exitTime_le_iff_exists hU γ s).2 ⟨s, le_rfl, hout⟩)

private lemma exitPoint_outside {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    (γ : Path (Ambient n)) (hfin : exitTime U γ ≠ ⊤) : exitPoint U γ ∉ U := by
  let s := (exitTime U γ).toNNReal
  have hs : (s : ℝ≥0∞) = exitTime U γ := ENNReal.coe_toNNReal hfin
  obtain ⟨u, hu, hout⟩ := (exitTime_le_iff_exists hU γ s).1 hs.ge
  have hsu : s ≤ u := by
    rw [← ENNReal.coe_le_coe, hs]
    exact (exitTime_le_iff_exists hU γ u).2 ⟨u, le_rfl, hout⟩
  have hEq : u = s := hu.antisymm hsu
  change γ s ∉ U
  simpa only [hEq] using hout

/-- An exit into an open window can be read from some rational-time continuation.
On that continuation, the first exit of the intersection occurs at the original exit point. -/
theorem localExit_rational_window {n : ℕ} {U W : Set (Ambient n)}
    (hU : IsOpen U) (hW : IsOpen W) (γ : Path (Ambient n))
    (hstart : γ 0 ∈ U) (hfin : exitTime U γ ≠ ⊤) (hpoint : exitPoint U γ ∈ W) :
    ∃ a : ℚ, let r := (a : ℝ).toNNReal
      r < (exitTime U γ).toNNReal ∧ γ r ∈ U ∩ W ∧
      exitTime (U ∩ W) (continuationAt r γ) = ((exitTime U γ).toNNReal - r : Time) ∧
      exitPoint (U ∩ W) (continuationAt r γ) = exitPoint U γ := by
  let s := (exitTime U γ).toNNReal
  have hExit : (s : ℝ≥0∞) = exitTime U γ := ENNReal.coe_toNNReal hfin
  have hOut : γ s ∉ U := exitPoint_outside hU γ hfin
  have hs : 0 < s := by
    apply pos_of_ne_zero
    intro hz
    exact hOut (hz.symm ▸ hstart)
  have hOpen : ∀ᶠ v in 𝓝 s, γ v ∈ W :=
    γ.continuous.continuousAt.eventually (hW.mem_nhds hpoint)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hOpen
  let u := max 0 ((s : ℝ) - δ)
  have hsu : u < (s : ℝ) := max_lt (by exact_mod_cast hs) (sub_lt_self _ hδ)
  obtain ⟨a, ha, has⟩ := exists_rat_btwn hsu
  let r := (a : ℝ).toNNReal
  have ha0 : 0 ≤ (a : ℝ) := (le_max_left 0 _).trans ha.le
  have hra : (r : ℝ) = a := Real.coe_toNNReal _ ha0
  have hrs : r < s := by
    exact_mod_cast (show (r : ℝ) < (s : ℝ) from hra ▸ has)
  have hWindow (v : Time) (hrv : r ≤ v) (hvs : v ≤ s) : γ v ∈ W := by
    apply hball
    change dist v s < δ
    have hvs' : (v : ℝ) ≤ (s : ℝ) := by exact_mod_cast hvs
    have hrv' : (r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hrv
    rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 hvs'), neg_sub]
    have hLow : (s : ℝ) - δ < (a : ℝ) := (le_max_right 0 _).trans_lt ha
    linarith
  have hInside (v : Time) (hv : v < s) : γ v ∈ U := by
    apply before_exit_mem hU γ
    rw [← hExit, ENNReal.coe_lt_coe]
    exact hv
  have hStart : γ r ∈ U ∩ W := ⟨hInside r hrs, hWindow r le_rfl hrs.le⟩
  let D := U ∩ W
  let η := continuationAt r γ
  let d := s - r
  have he : r + d = s := add_tsub_cancel_of_le hrs.le
  have hle : exitTime D η ≤ (d : ℝ≥0∞) := by
    apply (exitTime_le_iff_exists (hU.inter hW) η d).2
    refine ⟨d, le_rfl, ?_⟩
    simpa only [η, continuationAt_apply, he] using fun h : γ s ∈ D => hOut h.1
  have hge : (d : ℝ≥0∞) ≤ exitTime D η := by
    by_contra! hlt
    have hf : exitTime D η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    let z := (exitTime D η).toNNReal
    have hz : (z : ℝ≥0∞) = exitTime D η := ENNReal.coe_toNNReal hf
    have hzd : z < d := by rwa [← hz, ENNReal.coe_lt_coe] at hlt
    obtain ⟨v, hv, hout⟩ := (exitTime_le_iff_exists (hU.inter hW) η z).1 hz.ge
    have hvd : v < d := hv.trans_lt hzd
    have hvs : r + v < s := by
      calc
        r + v = v + r := add_comm _ _
        _ < d + r := add_lt_add_left hvd r
        _ = s := (add_comm d r).trans he
    apply hout
    simpa only [η, continuationAt_apply] using
      (show γ (r + v) ∈ D from
        ⟨hInside _ hvs, hWindow _ le_self_add hvs.le⟩)
  have htime : exitTime D η = (d : ℝ≥0∞) := hle.antisymm hge
  refine ⟨a, hrs, hStart, htime, ?_⟩
  change η (exitTime D η).toNNReal = γ s
  rw [htime, ENNReal.toNNReal_coe]
  change continuationAt r γ d = γ s
  rw [continuationAt_apply, he]

/-- Finite exits whose endpoint lies in the specified set. -/
def exitEvent {n : ℕ} (D S : Set (Ambient n)) : Set (Path (Ambient n)) :=
  {γ | exitTime D γ ≠ ⊤ ∧ exitPoint D γ ∈ S}

theorem measurableSet_exitEvent {n : ℕ} {D S : Set (Ambient n)}
    (hD : IsOpen D) (hS : MeasurableSet S) : MeasurableSet (exitEvent D S) :=
  (measurableSet_finiteExit hD).inter (hS.preimage (measurable_exitPoint hD))

theorem harmonicMeasure_apply_eq_exitEvent {n : ℕ} (p : Ambient n)
    {D S : Set (Ambient n)} (hD : IsOpen D) (hS : MeasurableSet S) :
    harmonicMeasure D p S = euclideanWiener n p (exitEvent D S) := by
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw,
    Measure.map_apply (measurable_exitPoint hD) hS,
    Measure.restrict_apply (hS.preimage (measurable_exitPoint hD))]
  exact congrArg (euclideanWiener n p) (Set.inter_comm _ _)

/-- The position at a fixed deterministic time and the future increments are independent. -/
theorem indepFun_position_futurePath_euclideanWiener {n : ℕ} (p : Ambient n) (s : Time) :
    IndepFun (fun γ : Path (Ambient n) => γ s) (futurePath s) (euclideanWiener n p) := by
  have h := (indepFun_stoppedPast_futurePath_euclideanWiener p s).comp
    (ContinuousMap.measurable_eval s) measurable_id
  simpa only [Function.comp_def, id_eq, stoppedPast_apply, min_self] using h

private def continuationExitEvent {n : ℕ} (D S : Set (Ambient n)) (s : Time) :
    Set (Path (Ambient n)) :=
  {γ | γ s ∈ D ∧ continuationAt s γ ∈ exitEvent D S}

private lemma measure_continuationExitEvent_eq_zero {n : ℕ} (p : Ambient n)
    {D S : Set (Ambient n)} (hD : IsOpen D) (hS : MeasurableSet S)
    (hZero : ∀ x ∈ D, harmonicMeasure D x S = 0) (s : Time) :
    euclideanWiener n p (continuationExitEvent D S s) = 0 := by
  let μ := euclideanWiener n p
  let v := euclideanWiener n 0
  let E := exitEvent D S
  let f (γ : Path (Ambient n)) := γ s
  let g := futurePath (E := Ambient n) s
  let B : Set (Ambient n × Path (Ambient n)) :=
    {z | z.1 ∈ D ∧ translatePath z.1 z.2 ∈ E}
  have hE : MeasurableSet E := measurableSet_exitEvent hD hS
  have hB : MeasurableSet B := (measurable_fst hD.measurableSet).inter
    (measurable_translatePath hE)
  have hf : Measurable f := ContinuousMap.measurable_eval s
  have hg : Measurable g := measurable_futurePath_stopped measurable_const
  have hmap : μ.map (fun γ => (f γ, g γ)) = (μ.map f).prod v := by
    have h := (indepFun_position_futurePath_euclideanWiener p s).map_prod_eq_prod_map_map
      hf.aemeasurable hg.aemeasurable
    simpa only [μ, f, g, v, map_futurePath_euclideanWiener] using h
  change μ ((fun γ => (f γ, g γ)) ⁻¹' B) = 0
  rw [← Measure.map_apply (hf.prodMk hg) hB, hmap]
  apply Measure.measure_prod_null_of_ae_null hB
  filter_upwards with x
  change v (Prod.mk x ⁻¹' B) = 0
  by_cases hx : x ∈ D
  · have hsec : Prod.mk x ⁻¹' B = translatePath x ⁻¹' E := by
      ext z
      simp [B, hx]
    have ht : Measurable (translatePath x) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    rw [hsec, ← Measure.map_apply ht hE]
    change ((euclideanWiener n 0).map (translatePath x)) E = 0
    rw [map_translatePath_euclideanWiener, ← harmonicMeasure_apply_eq_exitEvent x hD hS]
    exact hZero x hx
  · have hsec : Prod.mk x ⁻¹' B = ∅ := by ext z; simp [B, hx]
    rw [hsec, measure_empty]

/-- If a Borel set in the open window is null for every interior pole of the local intersection
domain, it is null for the original harmonic measure at every interior pole. Exit laws here
already restrict to finite exits, so no finite-lifetime assumption is needed. -/
theorem harmonicMeasure_local_null {n : ℕ} {U W S : Set (Ambient n)} {p : Ambient n}
    (hU : IsOpen U) (hW : IsOpen W) (hS : MeasurableSet S) (hSW : S ⊆ W)
    (hp : p ∈ U) (hZero : ∀ x ∈ U ∩ W, harmonicMeasure (U ∩ W) x S = 0) :
    harmonicMeasure U p S = 0 := by
  let μ := euclideanWiener n p
  let D := U ∩ W
  let B (a : ℚ) := continuationExitEvent D S (a : ℝ).toNNReal
  have hB : μ (⋃ a, B a) = 0 :=
    measure_iUnion_null_iff.2 fun a => measure_continuationExitEvent_eq_zero
      p (hU.inter hW) hS hZero (a : ℝ).toNNReal
  have hsub : exitEvent U S ≤ᵐ[μ] ⋃ a, B a := by
    filter_upwards [euclideanWiener_ae_start p] with γ hγ
    rintro ⟨hf, hpoint⟩
    obtain ⟨a, _, hlocal, htime, hend⟩ :=
      localExit_rational_window hU hW γ (hγ.symm ▸ hp) hf (hSW hpoint)
    exact Set.mem_iUnion.2 ⟨a, hlocal, htime.symm ▸ ENNReal.coe_ne_top, hend.symm ▸ hpoint⟩
  rw [harmonicMeasure_apply_eq_exitEvent p hU hS]
  exact measure_mono_null_ae hsub hB

end

end Harmonic
