module

public import Harmonic.EuclideanMarkov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Dynkin's formula at bounded first exits

Deterministic-time independence transfers a uniform one-step estimate to
increments integrated on events in the past. Summing the resulting estimates
on a uniform partition and letting the mesh go to zero gives the stopped
identity.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology Interval

public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

private theorem integral_wiener_translate (f : Ambient n → ℝ)
    (hf : Measurable f) (x : Ambient n) (h : Time) :
    (∫ path, f (x + path h) ∂euclideanWiener n 0) =
      ∫ path, f (path h) ∂euclideanWiener n x := by
  rw [euclideanWiener_eq_map, euclideanWiener_eq_map,
    integral_map (measurable_assemblePaths 0).aemeasurable
      (f := fun path ↦ f (x + path h))
      (hf.comp ((ContinuousMap.measurable_eval h).const_add x)).aestronglyMeasurable,
    integral_map (measurable_assemblePaths x).aemeasurable
      (f := fun path ↦ f (path h))
      (hf.comp (ContinuousMap.measurable_eval h)).aestronglyMeasurable]
  simp only [assemblePaths_apply, zero_add]

/-- The uniform error for a Brownian increment persists when the increment
is multiplied by the indicator of survival up to its left endpoint. -/
private theorem abs_integral_step_error_le {domain : Set (Ambient n)}
    (hD : IsOpen domain) (pole : Ambient n) (s h : Time)
    {f g : Ambient n → ℝ} (hf : Measurable f) (hg : Measurable g)
    {F G R : ℝ} (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G)
    (hR : 0 ≤ R)
    (hstep : ∀ x, |(∫ path, f (path h) ∂euclideanWiener n x) -
      f x - (h : ℝ) * g x| ≤ R) :
    |∫ path, {path | (s : ℝ≥0∞) < exitTime domain path}.indicator
      (fun path ↦ f (path (s + h)) - f (path s) - (h : ℝ) * g (path s))
      path ∂euclideanWiener n pole| ≤ R := by
  let A : Set (Path (Ambient n)) := {path | (s : ℝ≥0∞) < exitTime domain path}
  have hA : MeasurableSet A :=
    (measurable_exitTime hD) (measurableSet_Ioi (a := (s : ℝ≥0∞)))
  let e : Path (Ambient n) × Path (Ambient n) → ℝ :=
    Prod.fst ⁻¹' A |>.indicator (fun p ↦
      f (p.1 s + p.2 h) - f (p.1 s) - (h : ℝ) * g (p.1 s))
  have he : Measurable e := by
    apply Measurable.indicator _ (measurable_fst hA)
    have hs : Measurable (fun p : Path (Ambient n) × Path (Ambient n) ↦ p.1 s) :=
      (ContinuousMap.measurable_eval s).comp measurable_fst
    have hh : Measurable (fun p : Path (Ambient n) × Path (Ambient n) ↦ p.2 h) :=
      (ContinuousMap.measurable_eval h).comp measurable_snd
    exact ((hf.comp (hs.add hh)).sub (hf.comp hs)).sub ((hg.comp hs).const_mul (h : ℝ))
  have hP : Measurable (stoppedPast (E := Ambient n) s) :=
    (measurable_stoppedPast s).mono (pathEvaluationFiltration.le _) le_rfl
  have hQ : Measurable (futurePath (E := Ambient n) s) :=
    measurable_futurePath_stopped measurable_const
  have hsame : ∀ path, stoppedPast s path ∈ A ↔ path ∈ A := by
    intro path
    change (s : ℝ≥0∞) < exitTime domain (stoppedPast s path) ↔
      (s : ℝ≥0∞) < exitTime domain path
    simp only [← not_le, exitTime_le_iff_exists hD]
    apply not_congr
    constructor <;> rintro ⟨u, hu, hExit⟩ <;>
      exact ⟨u, hu, by simpa only [stoppedPast_apply, min_eq_left hu] using hExit⟩
  have hpull : ∀ path, e (stoppedPast s path, futurePath s path) =
      A.indicator (fun path ↦ f (path (s + h)) - f (path s) -
        (h : ℝ) * g (path s)) path := by
    intro path
    by_cases hp : path ∈ A
    · have hp' : (stoppedPast s path, futurePath s path) ∈ Prod.fst ⁻¹' A :=
        (hsame path).2 hp
      simp [e, Set.indicator_of_mem hp', Set.indicator_of_mem hp, add_sub_cancel]
    · have hp' : (stoppedPast s path, futurePath s path) ∉ Prod.fst ⁻¹' A :=
        fun hx ↦ hp ((hsame path).1 hx)
      simp [e, Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  let μ := (euclideanWiener n pole).map (stoppedPast s)
  let ν := euclideanWiener n 0
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have heInt : Integrable e (μ.prod ν) := by
    refine Integrable.of_bound he.aestronglyMeasurable (2 * F + (h : ℝ) * G)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF (p.1 s))
    have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG (p.1 s))
    by_cases hp : p ∈ Prod.fst ⁻¹' A
    · rw [show e p = _ from Set.indicator_of_mem hp _]
      have h1 : |f (p.1 s + p.2 h) - f (p.1 s)| ≤ |f (p.1 s + p.2 h)| + |f (p.1 s)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (f (p.1 s + p.2 h)) (-f (p.1 s))
      have h2 : |f (p.1 s + p.2 h) - f (p.1 s) - (h : ℝ) * g (p.1 s)| ≤
          |f (p.1 s + p.2 h) - f (p.1 s)| + |(h : ℝ) * g (p.1 s)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (f (p.1 s + p.2 h) - f (p.1 s)) (-((h : ℝ) * g (p.1 s)))
      calc
        |f (p.1 s + p.2 h) - f (p.1 s) - (h : ℝ) * g (p.1 s)| ≤
            |f (p.1 s + p.2 h)| + |f (p.1 s)| + |(h : ℝ) * g (p.1 s)| :=
          h2.trans (add_le_add_left h1 _)
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg h.coe_nonneg]
          linarith [hF (p.1 s + p.2 h), hF (p.1 s),
            mul_le_mul_of_nonneg_left (hG (p.1 s)) h.coe_nonneg]
    · rw [show e p = 0 from Set.indicator_of_notMem hp _, abs_zero]
      positivity
  change |∫ path, A.indicator _ path ∂euclideanWiener n pole| ≤ R
  simp_rw [← hpull]
  rw [← integral_map (hP.prodMk hQ).aemeasurable he.aestronglyMeasurable,
    (indepFun_stoppedPast_futurePath_euclideanWiener pole s).map_prod_eq_prod_map_map
      hP.aemeasurable hQ.aemeasurable,
    map_futurePath_euclideanWiener]
  change |∫ p, e p ∂(μ.prod ν)| ≤ R
  rw [integral_prod e heInt, ← Real.norm_eq_abs]
  have hx : ∀ p : Path (Ambient n), ‖∫ q, e (p, q) ∂ν‖ ≤ R := by
    intro p
    by_cases hp : p ∈ A
    · have hEval : ∀ q : Path (Ambient n), (p, q) ∈ Prod.fst ⁻¹' A := fun _ ↦ hp
      simp only [e, Set.indicator_of_mem (hEval _)]
      have hFint : Integrable (fun q : Path (Ambient n) ↦ f (p s + q h)) ν :=
        Integrable.of_bound
          (hf.comp ((ContinuousMap.measurable_eval h).const_add (p s))).aestronglyMeasurable
          F (Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hF (p s + q h))
      have hFsub : Integrable (fun q : Path (Ambient n) ↦ f (p s + q h) - f (p s)) ν :=
        hFint.sub (integrable_const _)
      rw [integral_sub hFsub (integrable_const ((h : ℝ) * g (p s))),
        integral_sub hFint (integrable_const (f (p s)))]
      simpa [ν, Real.norm_eq_abs, integral_wiener_translate f hf] using hstep (p s)
    · have hEval : ∀ q : Path (Ambient n), (p, q) ∉ Prod.fst ⁻¹' A := fun _ ↦ hp
      simpa [e, Set.indicator_of_notMem (hEval _)] using hR
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hx)

/-- First exit from a domain, stopped at a finite deterministic horizon. -/
@[expose] def boundedExitTime (domain : Set (Ambient n)) (T : Time)
    (path : Path (Ambient n)) : Time :=
  (min (exitTime domain path) (T : ℝ≥0∞)).toNNReal

theorem coe_boundedExitTime (domain : Set (Ambient n)) (T : Time)
    (path : Path (Ambient n)) :
    (boundedExitTime domain T path : ℝ≥0∞) = min (exitTime domain path) (T : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.coe_lt_top))

theorem boundedExitTime_le (domain : Set (Ambient n)) (T : Time)
    (path : Path (Ambient n)) : boundedExitTime domain T path ≤ T := by
  rw [← ENNReal.coe_le_coe, coe_boundedExitTime]
  exact min_le_right _ _

theorem measurable_boundedExitTime {domain : Set (Ambient n)} (hD : IsOpen domain)
    (T : Time) : Measurable (boundedExitTime domain T) :=
  ((measurable_exitTime hD).min measurable_const).ennreal_toNNReal

/-- A path occupation integral up to a measurable finite time is measurable. -/
theorem measurable_path_occupation {σ : Path (Ambient n) → Time} (hσ : Measurable σ)
    {g : Ambient n → ℝ} (hg : Measurable g) :
    Measurable (fun path ↦ ∫ s in (0 : ℝ)..(σ path : ℝ), g (path (Real.toNNReal s))) := by
  let A : Set (Path (Ambient n) × ℝ) := {p | p.2 ∈ Ioc 0 (σ p.1 : ℝ)}
  let H := A.indicator (fun p ↦ g (p.1 (Real.toNNReal p.2)))
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp (hσ.comp measurable_fst)))
  have hH : Measurable H := (hg.comp (continuous_eval.measurable.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))).indicator hA
  have hInt := (hH.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hInt using 1
  funext path
  rw [intervalIntegral.integral_of_le (σ path).coe_nonneg, ← integral_indicator measurableSet_Ioc]
  rfl

/-- Measurable bounded tests have integrable occupation up to a bounded
first exit under any finite measure on path space. -/
theorem integrable_boundedExit_occupation {domain : Set (Ambient n)} (hD : IsOpen domain)
    (T : Time) {g : Ambient n → ℝ} (hg : Measurable g) {G : ℝ} (hG : ∀ x, |g x| ≤ G)
    (μ : Measure (Path (Ambient n))) [IsFiniteMeasure μ] :
    Integrable (fun path ↦ ∫ s in (0 : ℝ)..(boundedExitTime domain T path : ℝ),
      g (path (Real.toNNReal s))) μ := by
  refine Integrable.of_bound
    (measurable_path_occupation (measurable_boundedExitTime hD T) hg).aestronglyMeasurable
    ((T : ℝ) * G) (Eventually.of_forall fun path ↦ ?_)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (boundedExitTime domain T path : ℝ))
    (f := fun s ↦ g (path (Real.toNNReal s))) (C := G)
    (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hG (path (Real.toNNReal s)))
  simp only [sub_zero, abs_of_nonneg (boundedExitTime domain T path).coe_nonneg] at hBound
  exact hBound.trans (by
    rw [mul_comm G]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast boundedExitTime_le domain T path)
      ((abs_nonneg _).trans (hG 0)))

private theorem lt_boundedExitTime {domain : Set (Ambient n)} {T s : Time}
    (hs : s < T) (path : Path (Ambient n)) :
    s < boundedExitTime domain T path ↔ (s : ℝ≥0∞) < exitTime domain path := by
  rw [← ENNReal.coe_lt_coe, coe_boundedExitTime, lt_min_iff]
  simp [hs]

private def timeMesh (T : Time) (m : ℕ) : Time := T / ((m + 1 : ℕ) : Time)

private def timeGrid (T : Time) (m k : ℕ) : Time := (k : Time) * timeMesh T m

private theorem timeMesh_pos {T : Time} (hT : 0 < T) (m : ℕ) : 0 < timeMesh T m := by
  unfold timeMesh
  positivity

private theorem timeGrid_zero (T : Time) (m : ℕ) : timeGrid T m 0 = 0 := by
  simp [timeGrid]

private theorem timeGrid_succ (T : Time) (m k : ℕ) :
    timeGrid T m (k + 1) = timeGrid T m k + timeMesh T m := by
  simp [timeGrid, add_mul]

private theorem timeGrid_last (T : Time) (m : ℕ) : timeGrid T m (m + 1) = T := by
  unfold timeGrid timeMesh
  rw [mul_comm, div_mul_cancel₀]
  positivity

private theorem timeGrid_strictMono {T : Time} (hT : 0 < T) (m : ℕ) :
    StrictMono (timeGrid T m) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (timeMesh_pos hT m)

private theorem timeGrid_exists (T : Time) (m : ℕ) {s : Time} (hs : s ≤ T) :
    ∃ k, s ≤ timeGrid T m k :=
  ⟨m + 1, (timeGrid_last T m).symm ▸ hs⟩

private def gridIndex (T : Time) (m : ℕ) {s : Time} (hs : s ≤ T) : ℕ :=
  Nat.find (timeGrid_exists T m hs)

private theorem gridIndex_le (T : Time) (m : ℕ) {s : Time} (hs : s ≤ T) :
    gridIndex T m hs ≤ m + 1 :=
  Nat.find_min' (timeGrid_exists T m hs) (by simpa [timeGrid_last] using hs)

private theorem le_timeGrid_index (T : Time) (m : ℕ) {s : Time} (hs : s ≤ T) :
    s ≤ timeGrid T m (gridIndex T m hs) :=
  Nat.find_spec (timeGrid_exists T m hs)

private theorem lt_gridIndex_iff {T : Time} (hT : 0 < T) (m k : ℕ) {s : Time}
    (hs : s ≤ T) : k < gridIndex T m hs ↔ timeGrid T m k < s := by
  constructor
  · exact fun hk ↦ lt_of_not_ge (Nat.find_min (timeGrid_exists T m hs) hk)
  · intro hk
    by_contra! hj
    exact not_lt_of_ge ((le_timeGrid_index T m hs).trans
      ((timeGrid_strictMono hT m).monotone hj)) hk

private theorem timeGrid_index_le {T : Time} (hT : 0 < T) (m : ℕ) {s : Time}
    (hs : s ≤ T) : timeGrid T m (gridIndex T m hs) ≤ s + timeMesh T m := by
  rcases Nat.eq_zero_or_pos (gridIndex T m hs) with h | hp
  · rw [h, timeGrid_zero]
    exact bot_le
  · obtain ⟨k, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have hk : k < gridIndex T m hs := by omega
    rw [h, timeGrid_succ]
    exact add_le_add_left ((lt_gridIndex_iff hT m k hs).1 hk).le _

private theorem tendsto_timeMesh (T : Time) :
    Tendsto (timeMesh T) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.1
  simp only [timeMesh, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_zero]
  have ht : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop ht

private theorem tendsto_timeGrid_index {T : Time} (hT : 0 < T) {s : Time} (hs : s ≤ T) :
    Tendsto (fun m ↦ timeGrid T m (gridIndex T m hs)) atTop (𝓝 s) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun m ↦ s + timeMesh T m) atTop (𝓝 s) from
      by simpa using tendsto_const_nhds.add (tendsto_timeMesh T))
  · exact fun m ↦ le_timeGrid_index T m hs
  · exact fun m ↦ timeGrid_index_le hT m hs

private def gridSurvival (domain : Set (Ambient n)) (T : Time) (m k : ℕ) :
    Set (Path (Ambient n)) :=
  {path | (timeGrid T m k : ℝ≥0∞) < exitTime domain path}

private theorem measurableSet_gridSurvival {domain : Set (Ambient n)} (hD : IsOpen domain)
    (T : Time) (m k : ℕ) : MeasurableSet (gridSurvival domain T m k) :=
  (measurable_exitTime hD) measurableSet_Ioi

private def meshSum (domain : Set (Ambient n)) (T : Time) (m : ℕ)
    (a : ℕ → Path (Ambient n) → ℝ) (path : Path (Ambient n)) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (gridSurvival domain T m k).indicator (a k) path

private theorem measurable_meshSum {domain : Set (Ambient n)} (hD : IsOpen domain)
    (T : Time) (m : ℕ) {a : ℕ → Path (Ambient n) → ℝ} (ha : ∀ k, Measurable (a k)) :
    Measurable (meshSum domain T m a) :=
  Finset.measurable_sum _ (fun k _ ↦ (ha k).indicator (measurableSet_gridSurvival hD T m k))

private theorem meshSum_eq {domain : Set (Ambient n)} {T : Time} (hT : 0 < T) (m : ℕ)
    (a : ℕ → Path (Ambient n) → ℝ) (path : Path (Ambient n)) :
    meshSum domain T m a path =
      ∑ k ∈ Finset.range (gridIndex T m (boundedExitTime_le domain T path)), a k path := by
  classical
  let j := gridIndex T m (boundedExitTime_le domain T path)
  have hj : j ≤ m + 1 := gridIndex_le T m _
  change ∑ k ∈ Finset.range (m + 1), (gridSurvival domain T m k).indicator (a k) path =
    ∑ k ∈ Finset.range j, a k path
  calc
    _ = ∑ k ∈ Finset.range (m + 1), if k < j then a k path else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkt : timeGrid T m k < T := by
        exact ((timeGrid_strictMono hT m) (Finset.mem_range.mp hk)).trans_le
          (timeGrid_last T m).le
      have hiff : path ∈ gridSurvival domain T m k ↔ k < j :=
        (lt_boundedExitTime hkt path).symm.trans
          (lt_gridIndex_iff hT m k (boundedExitTime_le domain T path)).symm
      by_cases hkj : k < j
      · simp [hkj, indicator_of_mem (hiff.mpr hkj)]
      · simp [hkj, indicator_of_notMem (fun h ↦ hkj (hiff.mp h))]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

private theorem timeMesh_mul_count (T : Time) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (timeMesh T m : ℝ) = (T : ℝ) := by
  exact_mod_cast timeGrid_last T m

private theorem abs_grid_sum_le {G : ℝ} (hG0 : 0 ≤ G) {T : Time} {m j : ℕ}
    (hj : j ≤ m + 1) {u : ℕ → ℝ} (hu : ∀ k, |u k| ≤ G) :
    |∑ k ∈ Finset.range j, (timeMesh T m : ℝ) * u k| ≤ (T : ℝ) * G := by
  calc
    _ ≤ ∑ k ∈ Finset.range j, |(timeMesh T m : ℝ) * u k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range j, (timeMesh T m : ℝ) * G := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (timeMesh T m).coe_nonneg]
      exact mul_le_mul_of_nonneg_left (hu k) (timeMesh T m).coe_nonneg
    _ = (j : ℝ) * ((timeMesh T m : ℝ) * G) := by simp [nsmul_eq_mul]
    _ ≤ ((m + 1 : ℕ) : ℝ) * ((timeMesh T m : ℝ) * G) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
    _ = _ := by rw [← mul_assoc, timeMesh_mul_count]

private theorem tendsto_stopped_left_sum {T : Time} (hT : 0 < T)
    {u : Time → ℝ} (hu : Continuous u) {j : ℕ → ℕ} (hj : ∀ m, j m ≤ m + 1)
    {σ : Time} (hEnd : Tendsto (fun m ↦ timeGrid T m (j m)) atTop (𝓝 σ)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (j m), (timeMesh T m : ℝ) * u (timeGrid T m k))
      atTop (𝓝 (∫ s in (0 : ℝ)..(σ : ℝ), u (Real.toNNReal s))) := by
  let a (m k : ℕ) : ℝ := timeGrid T m k
  let v (s : ℝ) := u (Real.toNNReal s)
  let I (m : ℕ) := ∫ s in (0 : ℝ)..a m (j m), v s
  let L (m : ℕ) := ∑ k ∈ Finset.range (j m), (timeMesh T m : ℝ) * v (a m k)
  have hv : Continuous v := hu.comp continuous_real_toNNReal
  have haNonneg (m k : ℕ) : 0 ≤ a m k := (timeGrid T m k).coe_nonneg
  have haT (m k : ℕ) (hk : k ≤ m + 1) : a m k ≤ (T : ℝ) := by
    exact_mod_cast ((timeGrid_strictMono hT m).monotone hk).trans (timeGrid_last T m).le
  have haDiff (m k : ℕ) : a m (k + 1) - a m k = timeMesh T m := by
    simp [a, timeGrid_succ]
  have hI : Tendsto I atTop (𝓝 (∫ s in (0 : ℝ)..(σ : ℝ), v s)) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hv.intervalIntegrable a b) 0).tendsto _).comp
      (NNReal.tendsto_coe.2 hEnd)
  have hD : Tendsto (fun m ↦ L m - I m) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hT0 : 0 ≤ (T : ℝ) := T.coe_nonneg
    let η := ε / ((T : ℝ) + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hv.continuousOn (s := Icc (0 : ℝ) (T : ℝ)))) η hη
    have hm : ∀ᶠ m in atTop, (timeMesh T m : ℝ) < δ :=
      (NNReal.tendsto_coe.2 (tendsto_timeMesh T)).eventually (gt_mem_nhds hδ)
    filter_upwards [hm] with m hm
    have hIeq : I m = ∑ k ∈ Finset.range (j m), ∫ s in a m k..a m (k + 1), v s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hv.intervalIntegrable (a m k) (a m (k + 1)))]
      simp [I, a, timeGrid_zero]
    have hLocal (k : ℕ) (hk : k ∈ Finset.range (j m)) :
        |(timeMesh T m : ℝ) * v (a m k) - (∫ s in a m k..a m (k + 1), v s)| ≤
          η * (timeMesh T m : ℝ) := by
      have hk' : k + 1 ≤ m + 1 := (Finset.mem_range.mp hk).trans_le (hj m)
      have hab : a m k ≤ a m (k + 1) := by
        linarith [haDiff m k, (timeMesh T m).coe_nonneg]
      have hsplit : (timeMesh T m : ℝ) * v (a m k) - (∫ s in a m k..a m (k + 1), v s) =
          ∫ s in a m k..a m (k + 1), (v (a m k) - v s) := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hv.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, haDiff]
      rw [hsplit, ← Real.norm_eq_abs]
      have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a m k) (b := a m (k + 1)) (f := fun s ↦ v (a m k) - v s)
        (C := η) (fun s hs ↦ by
          rw [uIoc_of_le hab] at hs
          have hkI : a m k ∈ Icc (0 : ℝ) (T : ℝ) := ⟨haNonneg m k,
            hab.trans (haT m (k + 1) hk')⟩
          have hsI : s ∈ Icc (0 : ℝ) (T : ℝ) := ⟨(haNonneg m k).trans hs.1.le,
            hs.2.trans (haT m (k + 1) hk')⟩
          have hdist : dist (a m k) s < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
            linarith [haDiff m k, hs.2]
          simpa only [Real.dist_eq, Real.norm_eq_abs] using (hmod _ hkI _ hsI hdist).le)
      simpa only [haDiff, abs_of_nonneg (timeMesh T m).coe_nonneg] using hBound
    rw [Real.dist_eq, sub_zero, show L m = _ from rfl, hIeq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range (j m),
          |(timeMesh T m : ℝ) * v (a m k) - (∫ s in a m k..a m (k + 1), v s)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (j m), η * (timeMesh T m : ℝ) :=
        Finset.sum_le_sum hLocal
      _ = η * a m (j m) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, a, timeGrid,
          NNReal.coe_mul, NNReal.coe_natCast]
        ring
      _ ≤ η * (T : ℝ) := mul_le_mul_of_nonneg_left (haT m (j m) (hj m)) hη.le
      _ < ε := by
        rw [show ε = η * ((T : ℝ) + 1) from
          (div_mul_cancel₀ ε (ne_of_gt (show 0 < (T : ℝ) + 1 by positivity))).symm]
        nlinarith
  have hL := hD.add hI
  simpa only [sub_add_cancel, zero_add, L, a, v, Real.toNNReal_coe] using hL

set_option maxHeartbeats 600000 in
/-- Dynkin's formula for the Brownian first exit capped at a deterministic
time, under a uniform one-step generator estimate. -/
theorem dynkin_boundedExit_of_stepEstimate (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain) (T : Time)
    {f g : Ambient n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F G K : ℝ} (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G) (hK : 0 ≤ K)
    (hstep : ∀ x (h : Time), |(∫ path, f (path h) ∂euclideanWiener n x) -
      f x - (h : ℝ) * g x| ≤ K * (Real.sqrt (h : ℝ)) ^ 3) :
    (∫ path, f (path (boundedExitTime domain T path)) ∂euclideanWiener n pole) - f pole =
      ∫ path, (∫ s in (0 : ℝ)..(boundedExitTime domain T path : ℝ),
        g (path (Real.toNNReal s))) ∂euclideanWiener n pole := by
  have hStart : (∫ path, f (path 0) ∂euclideanWiener n pole) = f pole :=
    integral_eq_const ((euclideanWiener_ae_start pole).mono fun _ ha ↦ congrArg f ha)
  by_cases hT : T = 0
  · subst T
    have hZero (path : Path (Ambient n)) : boundedExitTime domain 0 path = 0 :=
      le_antisymm (boundedExitTime_le domain 0 path) bot_le
    simp [hZero, hStart]
  have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
  let μ := euclideanWiener n pole
  let σ := boundedExitTime domain T
  let j (m : ℕ) (path : Path (Ambient n)) := gridIndex T m (boundedExitTime_le domain T path)
  let fT (m k : ℕ) (path : Path (Ambient n)) := f (path (timeGrid T m k))
  let gT (m k : ℕ) (path : Path (Ambient n)) :=
    (timeMesh T m : ℝ) * g (path (timeGrid T m k))
  let step (m k : ℕ) (path : Path (Ambient n)) := fT m (k + 1) path - fT m k path - gT m k path
  let error (m : ℕ) := meshSum domain T m (step m)
  let occupation (path : Path (Ambient n)) :=
    ∫ s in (0 : ℝ)..(σ path : ℝ), g (path (Real.toNNReal s))
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hfm (m k : ℕ) : Measurable (fT m k) :=
    hf.measurable.comp (ContinuousMap.measurable_eval _)
  have hgm (m k : ℕ) : Measurable (gT m k) :=
    (hg.measurable.comp (ContinuousMap.measurable_eval _)).const_mul _
  have hstepm (m k : ℕ) : Measurable (step m k) :=
    ((hfm m (k + 1)).sub (hfm m k)).sub (hgm m k)
  have hstepB (m k : ℕ) (path : Path (Ambient n)) :
      |step m k path| ≤ 2 * F + (timeMesh T m : ℝ) * G := by
    have hδ := (timeMesh T m).coe_nonneg
    simp only [step, fT, gT, abs_le]
    obtain ⟨hfa, hfb⟩ := abs_le.mp (hF (path (timeGrid T m k)))
    obtain ⟨hfc, hfd⟩ := abs_le.mp (hF (path (timeGrid T m (k + 1))))
    obtain ⟨hga, hgb⟩ := abs_le.mp (hG (path (timeGrid T m k)))
    have hga' := mul_le_mul_of_nonneg_left hga hδ
    have hgb' := mul_le_mul_of_nonneg_left hgb hδ
    rw [mul_neg] at hga'
    constructor <;> linarith
  have hErr (m : ℕ) (path : Path (Ambient n)) :
      error m path =
        fT m (j m path) path - f (path 0) -
          ∑ k ∈ Finset.range (j m path), gT m k path := by
    rw [show error m path = _ from meshSum_eq hTpos m (step m) path]
    simp only [step, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ fT m k path)]
    simp [fT, j, timeGrid_zero]
  have hOccLim (path : Path (Ambient n)) :
      Tendsto (fun m ↦ ∑ k ∈ Finset.range (j m path), gT m k path) atTop
        (𝓝 (occupation path)) :=
    tendsto_stopped_left_sum hTpos (hg.comp path.continuous)
      (fun m ↦ gridIndex_le T m (boundedExitTime_le domain T path))
      (tendsto_timeGrid_index hTpos (boundedExitTime_le domain T path))
  have hOccInt : Integrable occupation μ :=
    integrable_boundedExit_occupation hD T hg.measurable hG μ
  let q (path : Path (Ambient n)) := f (path (σ path))
  have hq : Measurable q :=
    hf.measurable.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_boundedExitTime hD T)))
  have hqInt : Integrable q μ :=
    Integrable.of_bound hq.aestronglyMeasurable F
      (Eventually.of_forall fun path ↦ by simpa only [Real.norm_eq_abs] using hF (path (σ path)))
  have h0Int : Integrable (fun path : Path (Ambient n) ↦ f (path 0)) μ :=
    Integrable.of_bound (hf.measurable.comp (ContinuousMap.measurable_eval 0)).aestronglyMeasurable
      F (Eventually.of_forall fun path ↦ by simpa only [Real.norm_eq_abs] using hF (path 0))
  have hErrBound (m : ℕ) (path : Path (Ambient n)) :
      ‖error m path‖ ≤ 2 * F + (T : ℝ) * G := by
    rw [Real.norm_eq_abs, hErr]
    have hsum : |∑ k ∈ Finset.range (j m path), gT m k path| ≤ (T : ℝ) * G :=
      abs_grid_sum_le hG0 (gridIndex_le T m _) (fun k ↦ hG (path (timeGrid T m k)))
    have hfB := hF (path (timeGrid T m (j m path)))
    have hf0B := hF (path 0)
    simp only [fT, abs_le] at hfB hf0B hsum ⊢
    constructor <;> linarith
  have hLimPoint (path : Path (Ambient n)) :
      Tendsto (fun m ↦ error m path) atTop (𝓝 (q path - f (path 0) - occupation path)) := by
    have h := ((hf.comp path.continuous).continuousAt.tendsto.comp
      (tendsto_timeGrid_index hTpos (boundedExitTime_le domain T path))).sub
        (tendsto_const_nhds (x := f (path 0)))
    exact (h.sub (hOccLim path)).congr fun m ↦ (hErr m path).symm
  have hLim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := error) (f := fun path ↦ q path - f (path 0) - occupation path)
    (fun _ ↦ 2 * F + (T : ℝ) * G)
    (fun m ↦ (measurable_meshSum hD T m (hstepm m)).aestronglyMeasurable)
    (integrable_const _) (fun m ↦ Eventually.of_forall (hErrBound m))
    (Eventually.of_forall hLimPoint)
  have hExpBound (m : ℕ) : |∫ path, error m path ∂μ| ≤
      K * (T : ℝ) * Real.sqrt (timeMesh T m : ℝ) := by
    have hInt (k : ℕ) : Integrable ((gridSurvival domain T m k).indicator (step m k)) μ :=
      (Integrable.of_bound (hstepm m k).aestronglyMeasurable
        (2 * F + (timeMesh T m : ℝ) * G) (Eventually.of_forall fun path ↦ by
          simpa only [Real.norm_eq_abs] using hstepB m k path)).indicator
        (measurableSet_gridSurvival hD T m k)
    change |∫ path, ∑ k ∈ Finset.range (m + 1),
      (gridSurvival domain T m k).indicator (step m k) path ∂μ| ≤ _
    rw [integral_finsetSum _ (fun k _ ↦ hInt k)]
    calc
      _ ≤ ∑ k ∈ Finset.range (m + 1),
          |∫ path, (gridSurvival domain T m k).indicator (step m k) path ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), K * (Real.sqrt (timeMesh T m : ℝ)) ^ 3 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa only [step, fT, gT, gridSurvival, timeGrid_succ, μ] using
          abs_integral_step_error_le hD pole (timeGrid T m k) (timeMesh T m)
            hf.measurable hg.measurable hF hG (by positivity) (fun x ↦ hstep x _)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs : (Real.sqrt (timeMesh T m : ℝ)) ^ 3 =
            (timeMesh T m : ℝ) * Real.sqrt (timeMesh T m : ℝ) := by
          rw [pow_succ, Real.sq_sqrt (timeMesh T m).coe_nonneg]
        rw [hs]
        calc
          _ = K * (((m + 1 : ℕ) : ℝ) * (timeMesh T m : ℝ)) *
              Real.sqrt (timeMesh T m : ℝ) := by ring
          _ = _ := by rw [timeMesh_mul_count]
  have hBoundLim : Tendsto (fun m ↦ K * (T : ℝ) *
      Real.sqrt (timeMesh T m : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K * (T : ℝ))).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
      (NNReal.tendsto_coe.2 (tendsto_timeMesh T)))
    simpa using h
  have hAbsLim : Tendsto (fun m ↦ |∫ path, error m path ∂μ|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBoundLim
      (fun _ ↦ abs_nonneg _) hExpBound
  have hIntZero := abs_eq_zero.mp (tendsto_nhds_unique hLim.abs hAbsLim)
  have hSub : Integrable (fun path : Path (Ambient n) ↦ q path - f (path 0)) μ :=
    hqInt.sub h0Int
  rw [integral_sub hSub hOccInt, integral_sub hqInt h0Int] at hIntZero
  change (∫ path, q path ∂μ) - (∫ path, f (path 0) ∂euclideanWiener n pole) -
    (∫ path, occupation path ∂μ) = 0 at hIntZero
  rw [hStart] at hIntZero
  exact sub_eq_zero.mp hIntZero

end

end Harmonic
