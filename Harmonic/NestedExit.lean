module

public import Harmonic.EuclideanMarkov
public import Harmonic.Exhaustion
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Adapted

/-!
# Brownian continuation between two open domains

When a Brownian path exits the smaller domain, continuation from the exit
point gives the law of exit from the larger domain. Poles on the complement
are covered by the first-exit definition, which stops at time zero there.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Harmonic

noncomputable section

def translatePath {n : ℕ} (x : Ambient n) (path : Path (Ambient n)) :
    Path (Ambient n) :=
  ⟨fun t ↦ x + path t, continuous_const.add path.continuous⟩

@[simp] theorem translatePath_apply {n : ℕ} (x : Ambient n) (path : Path (Ambient n)) (t : Time) :
    translatePath x path t = x + path t := by rfl

theorem measurable_translatePath {n : ℕ} :
    Measurable (fun xy : Ambient n × Path (Ambient n) ↦ translatePath xy.1 xy.2) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  exact measurable_fst.add ((ContinuousMap.measurable_eval (Y := Ambient n) t).comp measurable_snd)

theorem map_translatePath_euclideanWiener {n : ℕ} (x : Ambient n) :
    (euclideanWiener n 0).map (translatePath x) = euclideanWiener n x := by
  have hTranslate : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  simp only [euclideanWiener_eq_map]
  rw [Measure.map_map hTranslate (measurable_assemblePaths 0)]
  congr 1
  funext paths
  ext t i
  simp only [Function.comp_def, translatePath_apply, assemblePaths_apply, zero_add]

/-- Harmonic mass of any Borel target is a measurable function of the pole. -/
theorem measurable_harmonicMeasure_apply {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) : Measurable (fun p ↦ harmonicMeasure U p S) := by
  let shift : Ambient n × Path (Ambient n) → Path (Ambient n) := fun q ↦ translatePath q.1 q.2
  let A := {w : Path (Ambient n) | exitTime U w ≠ ⊤}
  let E := exitPoint U ⁻¹' S ∩ A
  have hPre : MeasurableSet (exitPoint U ⁻¹' S) := hS.preimage (measurable_exitPoint hU)
  have hE : MeasurableSet E := hPre.inter (measurableSet_finiteExit hU)
  have hShift : Measurable shift := measurable_translatePath
  have hSec := measurable_measure_prodMk_left (ν := euclideanWiener n 0) (hE.preimage hShift)
  convert hSec using 1
  funext p
  have hp : Measurable (translatePath p) := hShift.comp (measurable_const.prodMk measurable_id)
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw,
    Measure.map_apply (measurable_exitPoint hU) hS, Measure.restrict_apply hPre]
  change euclideanWiener n p E = euclideanWiener n 0 (translatePath p ⁻¹' E)
  rw [← map_translatePath_euclideanWiener p, Measure.map_apply hp hE]

private lemma exitTime_toNNReal_le_iff {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {path : Path (Ambient n)} (hfinite : exitTime D path ≠ ⊤) (t : Time) :
    (exitTime D path).toNNReal ≤ t ↔ ∃ s ≤ t, path s ∉ D := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfinite, exitTime_le_iff_exists hD]

private lemma exitPoint_notMem {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {path : Path (Ambient n)} (hfinite : exitTime D path ≠ ⊤) :
    exitPoint D path ∉ D := by
  classical
  have hh := (exitTime_ne_top_iff D path).mp hfinite
  have hc : IsClosed (outsideTimes D path) := hD.isClosed_compl.preimage path.continuous
  unfold exitPoint exitTime
  rw [ite_eq_left hh, ENNReal.toNNReal_coe]
  exact hc.csInf_mem hh (OrderBot.bddBelow _)

private theorem exitPoint_nesting {n : ℕ} (path : Path (Ambient n))
    {D U : Set (Ambient n)} (hU : IsOpen U) (hsub : D ⊆ U)
    (hFinite : exitTime U path ≠ ⊤) :
    exitPoint U path =
      exitPoint U (translatePath (exitPoint D path) (futurePath (exitTime D path).toNNReal path)) := by
  have hTime := exitTime_mono_domain hsub path
  have hDfinite := ne_top_of_le_ne_top hFinite hTime
  let s := (exitTime D path).toNNReal
  let t := (exitTime U path).toNNReal
  have hst : s ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hDfinite, ENNReal.coe_toNNReal hFinite]
    exact hTime
  let continuation := translatePath (exitPoint D path) (futurePath s path)
  have hCont (r : Time) : continuation r = path (s + r) := by
    change exitPoint D path + futurePath s path r = path (s + r)
    rw [futurePath_apply]
    change path s + (path (s + r) - path s) = path (s + r)
    rw [add_comm (path s), sub_add_cancel]
  have hAtExit : continuation (t - s) ∉ U := by
    rw [hCont, add_tsub_cancel_of_le hst]
    exact exitPoint_notMem hU hFinite
  have hContFinite : exitTime U continuation ≠ ⊤ :=
    (exitTime_ne_top_iff U continuation).mpr ⟨t - s, hAtExit⟩
  let v := (exitTime U continuation).toNNReal
  have hvUpper : v ≤ t - s :=
    (exitTime_toNNReal_le_iff hU hContFinite _).mpr ⟨_, le_rfl, hAtExit⟩
  have hvLower : t - s ≤ v := by
    have hOutside : path (s + v) ∉ U := hCont v ▸ exitPoint_notMem hU hContFinite
    have ht := (exitTime_toNNReal_le_iff hU hFinite (s + v)).mpr
      ⟨s + v, le_rfl, hOutside⟩
    exact tsub_le_iff_right.mpr (add_comm s v ▸ ht)
  change path t = continuation v
  rw [hCont, le_antisymm hvUpper hvLower, add_tsub_cancel_of_le hst]

private def stoppedPosition {n : ℕ} (D : Set (Ambient n)) (path : Path (Ambient n)) : Ambient n :=
  stoppedValue (fun t (γ : Path (Ambient n)) ↦ γ t) (exitTime D) path

private theorem measurable_stoppedPosition {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D) :
    Measurable[(exitTime_isStoppingTime hD).measurableSpace, inferInstance] (stoppedPosition D) := by
  have hA : StronglyAdapted (pathEvaluationFiltration (E := Ambient n))
      (fun t (path : Path (Ambient n)) ↦ path t) :=
    Filtration.stronglyAdapted_natural fun t ↦
      (ContinuousMap.measurable_eval (Y := Ambient n) t).stronglyMeasurable
  exact measurable_stoppedValue (hA.isStronglyProgressive_of_continuous fun path ↦ path.continuous)
    (exitTime_isStoppingTime hD)

private theorem stoppedPosition_eq_exitPoint {n : ℕ} {D : Set (Ambient n)} (path : Path (Ambient n))
    (hfinite : exitTime D path ≠ ⊤) : stoppedPosition D path = exitPoint D path := by
  unfold stoppedPosition stoppedValue exitPoint
  lift exitTime D path to ℝ≥0 using hfinite with r
  change path ((r : WithTop Time).untopA) = path ((r : ℝ≥0∞).toNNReal)
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, ENNReal.toNNReal_coe]
  exact congrArg path ((WithTop.untop_eq_iff _).mpr rfl)

/-- The joint law of the first exit position and the recentered future path
when the first exit is almost surely finite. -/
theorem joint_exit_and_future_of_ae_finite {n : ℕ} (p : Ambient n)
    {D : Set (Ambient n)} (hOpen : IsOpen D)
    (hExit : ∀ᵐ path ∂euclideanWiener n p, exitTime D path ≠ ⊤) :
    (euclideanWiener n p).map (fun path ↦ (exitPoint D path,
      futurePath (exitTime D path).toNNReal path)) =
      (harmonicMeasure D p).prod (euclideanWiener n 0) := by
  have : IsProbabilityMeasure (harmonicMeasure D p) :=
    firstExitLaw_isProbabilityMeasure hOpen _ hExit
  let μ := euclideanWiener n p
  let future : Path (Ambient n) → Path (Ambient n) :=
    fun path ↦ futurePath (exitTime D path).toNNReal path
  have hpos := measurable_stoppedPosition hOpen
  have hposGlobal : Measurable (stoppedPosition D) :=
    hpos.mono (exitTime_isStoppingTime hOpen).measurableSpace_le le_rfl
  have hFuture : Measurable future :=
    measurable_futurePath_stopped (ENNReal.measurable_toNNReal.comp (measurable_exitTime hOpen))
  have hAE : stoppedPosition D =ᵐ[μ] exitPoint D :=
    hExit.mono fun path h ↦ stoppedPosition_eq_exitPoint path h
  have hmapPos : μ.map (stoppedPosition D) = harmonicMeasure D p := by
    rw [harmonicMeasure_eq_firstExitLaw,
      firstExitLaw_eq_map_of_ae_finiteExit μ D hExit, Measure.map_congr hAE]
  have hMapPair : μ.map (fun path ↦ (stoppedPosition D path, future path)) =
      (harmonicMeasure D p).prod (euclideanWiener n 0) := by
    symm
    refine Measure.prod_eq fun S T hS hT ↦ ?_
    have hA := hpos hS
    have hMarkov := map_restrict_futurePath_aeFiniteStoppingTime
      (fun s _ hs ↦ map_restrict_futurePath_euclideanWiener p s hs)
      (exitTime_isStoppingTime hOpen) hA (ae_restrict_of_ae hExit)
    have hMarkovT := congrArg (fun m : Measure (Path (Ambient n)) ↦ m T) hMarkov
    change ((μ.restrict (stoppedPosition D ⁻¹' S)).map future) T =
      (μ (stoppedPosition D ⁻¹' S) • euclideanWiener n 0) T at hMarkovT
    rw [Measure.map_apply hFuture hT, Measure.restrict_apply (hFuture hT),
      smul_apply, smul_eq_mul, inter_comm] at hMarkovT
    rw [Measure.map_apply (hposGlobal.prodMk hFuture) (hS.prod hT),
      ← hmapPos, Measure.map_apply hposGlobal hS]
    exact hMarkovT
  exact (Measure.map_congr (hAE.mono fun _ hp ↦ by rw [hp])).symm.trans hMapPair

/-- The first exit of a bounded open set gives the independent future law. -/
theorem joint_exit_and_future {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D : Set (Ambient n)} (hOpen : IsOpen D) (hbounded : Bornology.IsBounded D) :
    (euclideanWiener n p).map (fun path ↦ (exitPoint D path,
      futurePath (exitTime D path).toNNReal path)) =
      (harmonicMeasure D p).prod (euclideanWiener n 0) :=
  joint_exit_and_future_of_ae_finite p hOpen (euclideanWiener_ae_finiteExit hn p hbounded)

/-- Continuing Brownian motion after the first exit from a smaller open set
gives the first-exit measure of a larger open set with a.s.-finite exits. -/
theorem harmonicMeasure_nested_apply_of_ae_finite {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hFin : ∀ x : Ambient n, ∀ᵐ path ∂euclideanWiener n x, exitTime U path ≠ ⊤)
    {S : Set (Ambient n)} (hS : MeasurableSet S) :
    harmonicMeasure U p S = ∫⁻ x, harmonicMeasure U x S ∂harmonicMeasure D p := by
  let μ := euclideanWiener n p
  let read : Ambient n × Path (Ambient n) → Ambient n :=
    fun q ↦ exitPoint U (translatePath q.1 q.2)
  let pair : Path (Ambient n) → Ambient n × Path (Ambient n) :=
    fun path ↦ (exitPoint D path, futurePath (exitTime D path).toNNReal path)
  have hRead : Measurable read := (measurable_exitPoint hU).comp measurable_translatePath
  have hPair : Measurable pair := (measurable_exitPoint hD).prodMk
    (measurable_futurePath_stopped (ENNReal.measurable_toNNReal.comp (measurable_exitTime hD)))
  have hUfinite : ∀ᵐ path ∂μ, exitTime U path ≠ ⊤ := hFin p
  have hDfinite : ∀ᵐ path ∂μ, exitTime D path ≠ ⊤ := hUfinite.mono fun path h ↦
    ne_top_of_le_ne_top h (exitTime_mono_domain hDU path)
  have hEval : exitPoint U =ᵐ[μ] read ∘ pair :=
    hUfinite.mono fun path h ↦ exitPoint_nesting path hU hDU h
  rw [harmonicMeasure_eq_firstExitLaw,
    firstExitLaw_eq_map_of_ae_finiteExit μ U hUfinite, Measure.map_congr hEval,
    ← Measure.map_map hRead hPair, joint_exit_and_future_of_ae_finite p hD hDfinite,
    Measure.map_apply hRead hS, Measure.prod_apply (hRead hS)]
  congr 1
  funext x
  have hTranslate : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [harmonicMeasure_eq_firstExitLaw,
    firstExitLaw_eq_map_of_ae_finiteExit _ _ (hFin x),
    ← map_translatePath_euclideanWiener x, Measure.map_map (measurable_exitPoint hU) hTranslate,
    Measure.map_apply ((measurable_exitPoint hU).comp hTranslate) hS]
  rfl

/-- In the bounded case, almost-sure finiteness is automatic. -/
theorem harmonicMeasure_nested_apply {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hUb : Bornology.IsBounded U) {S : Set (Ambient n)} (hS : MeasurableSet S) :
    harmonicMeasure U p S = ∫⁻ x, harmonicMeasure U x S ∂harmonicMeasure D p :=
  harmonicMeasure_nested_apply_of_ae_finite p hD hU hDU
    (fun x ↦ euclideanWiener_ae_finiteExit hn x hUb) hS

/-- Replacing the entrance measure by any measure in its null class preserves
the null sets of the continued exit. -/
theorem harmonicMeasure_nested_null_iff {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hFin : ∀ x : Ambient n, ∀ᵐ path ∂euclideanWiener n x, exitTime U path ≠ ⊤)
    (ν : Measure (Ambient n)) (hAC : harmonicMeasure D p ≪ ν) (hCA : ν ≪ harmonicMeasure D p)
    {S : Set (Ambient n)} (hS : MeasurableSet S) :
    harmonicMeasure U p S = 0 ↔ ∀ᵐ x ∂ν, harmonicMeasure U x S = 0 := by
  rw [harmonicMeasure_nested_apply_of_ae_finite p hD hU hDU hFin hS,
    lintegral_eq_zero_iff (measurable_harmonicMeasure_apply hU hS)]
  exact ⟨fun h ↦ hCA.ae_le h, fun h ↦ hAC.ae_le h⟩

/-- The first-exit convention gives a point mass at a pole outside the open set. -/
theorem harmonicMeasure_of_notMem {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    {x : Ambient n} (hx : x ∉ U) : harmonicMeasure U x = Measure.dirac x := by
  let W := euclideanWiener n x
  have ht : ∀ᵐ w ∂W, exitTime U w = 0 := by
    filter_upwards [euclideanWiener_ae_start x] with w hw
    exact le_antisymm ((exitTime_le_iff_exists hU w 0).mpr ⟨0, le_rfl, hw ▸ hx⟩) bot_le
  have he : exitPoint U =ᵐ[W] (fun _ ↦ x) := by
    filter_upwards [ht, euclideanWiener_ae_start x] with w hw hw'
    simpa [exitPoint, hw] using hw'
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _
    (ht.mono fun _ h ↦ h ▸ ENNReal.zero_ne_top), Measure.map_congr he]
  simp [W]

/-- Brownian paths ending on a common boundary patch are already stopped
when continued into the larger domain. -/
theorem harmonicMeasure_le_of_target_subset_compl {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hFin : ∀ x : Ambient n, ∀ᵐ path ∂euclideanWiener n x, exitTime U path ≠ ⊤)
    {S : Set (Ambient n)} (hS : MeasurableSet S) (hOut : S ⊆ Uᶜ) :
    harmonicMeasure D p S ≤ harmonicMeasure U p S := by
  rw [harmonicMeasure_nested_apply_of_ae_finite p hD hU hDU hFin hS]
  calc
    _ = ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂harmonicMeasure D p := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ ≤ _ := lintegral_mono fun x ↦ by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, harmonicMeasure_of_notMem hU (hOut hx),
          Measure.dirac_apply' _ hS, indicator_of_mem hx]
        exact le_rfl
      · rw [indicator_of_notMem hx]
        exact zero_le

/-- On any measurable common patch of the two boundaries, restriction of the
smaller domain's actual exit measure is dominated by the larger exit measure. -/
theorem harmonicMeasure_restrict_le_of_subset_compl {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hFin : ∀ x : Ambient n, ∀ᵐ path ∂euclideanWiener n x, exitTime U path ≠ ⊤)
    {A : Set (Ambient n)} (hA : MeasurableSet A) (hOut : A ⊆ Uᶜ) :
    (harmonicMeasure D p).restrict A ≤ (harmonicMeasure U p).restrict A := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  exact harmonicMeasure_le_of_target_subset_compl p hD hU hDU hFin (hS.inter hA)
    (inter_subset_right.trans hOut)

end

end Harmonic
