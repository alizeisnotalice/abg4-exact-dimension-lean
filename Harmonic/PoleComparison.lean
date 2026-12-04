module

public import Harmonic.LocalExitComparison
public import Mathlib.MeasureTheory.Measure.Support
import Harmonic.OrthogonalProjection
import Harmonic.PlaneEntrance
import Harmonic.CoordinateSymmetry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Comparison of poles for Brownian exit laws

At a fixed time the continuation has independent centered increments. The only
error in using the continuation to compute the original exit event comes from
paths that have exited the domain by that time. Gaussian smoothing gives
continuity in the pole. Orthogonal invariance gives full support of the centered
ball exit law on its sphere, so zero exit mass propagates through a connected
domain.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

@[expose] public section

namespace Harmonic

noncomputable section

private lemma before_exit_mem' {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    (γ : Path (Ambient n)) {s : Time} (hs : (s : ℝ≥0∞) < exitTime U γ) : γ s ∈ U := by
  by_contra hout
  exact (not_le_of_gt hs) ((exitTime_le_iff_exists hU γ s).2 ⟨s, le_rfl, hout⟩)

private lemma exitPoint_notMem' {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    (γ : Path (Ambient n)) (hfin : exitTime U γ ≠ ⊤) : exitPoint U γ ∉ U := by
  let s := (exitTime U γ).toNNReal
  have hs : (s : ℝ≥0∞) = exitTime U γ := ENNReal.coe_toNNReal hfin
  obtain ⟨u, hu, hout⟩ := (exitTime_le_iff_exists hU γ s).1 hs.ge
  have hsu : s ≤ u := by
    rw [← ENNReal.coe_le_coe, hs]
    exact (exitTime_le_iff_exists hU γ u).2 ⟨u, le_rfl, hout⟩
  change γ s ∉ U
  simpa only [hu.antisymm hsu] using hout

/-- Continuation before the first exit preserves every finite exit event. -/
theorem continuationAt_mem_exitEvent_iff {n : ℕ} {U S : Set (Ambient n)} (hU : IsOpen U)
    (γ : Path (Ambient n)) {r : Time} (hr : (r : ℝ≥0∞) < exitTime U γ) :
    continuationAt r γ ∈ exitEvent U S ↔ γ ∈ exitEvent U S := by
  let η := continuationAt r γ
  by_cases hfin : exitTime U γ ≠ ⊤
  · let s := (exitTime U γ).toNNReal
    have hExit : (s : ℝ≥0∞) = exitTime U γ := ENNReal.coe_toNNReal hfin
    have hrs : r < s := by rwa [← hExit, ENNReal.coe_lt_coe] at hr
    let d := s - r
    have he : r + d = s := add_tsub_cancel_of_le hrs.le
    have hle : exitTime U η ≤ (d : ℝ≥0∞) := by
      apply (exitTime_le_iff_exists hU η d).2
      refine ⟨d, le_rfl, ?_⟩
      simpa only [η, continuationAt_apply, he, exitPoint, s] using exitPoint_notMem' hU γ hfin
    have hf : exitTime U η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hge : (d : ℝ≥0∞) ≤ exitTime U η := by
      by_contra! hlt
      let z := (exitTime U η).toNNReal
      have hz : (z : ℝ≥0∞) = exitTime U η := ENNReal.coe_toNNReal hf
      have hzd : z < d := by rwa [← hz, ENNReal.coe_lt_coe] at hlt
      obtain ⟨v, hv, hout⟩ := (exitTime_le_iff_exists hU η z).1 hz.ge
      have hvs : r + v < s := by
        calc
          r + v = v + r := add_comm _ _
          _ < d + r := add_lt_add_left (hv.trans_lt hzd) _
          _ = s := (add_comm d r).trans he
      have hh : (↑(r + v) : ℝ≥0∞) < exitTime U γ := by
        rw [← hExit, ENNReal.coe_lt_coe]
        exact hvs
      exact hout (by simpa only [η, continuationAt_apply] using before_exit_mem' hU γ hh)
    have ht : exitTime U η = (d : ℝ≥0∞) := hle.antisymm hge
    have hpoint : exitPoint U η = exitPoint U γ := by
      change η (exitTime U η).toNNReal = γ s
      rw [ht, ENNReal.toNNReal_coe]
      change continuationAt r γ d = γ s
      rw [continuationAt_apply, he]
    change η ∈ exitEvent U S ↔ γ ∈ exitEvent U S
    change (exitTime U η ≠ ⊤ ∧ exitPoint U η ∈ S) ↔
      (exitTime U γ ≠ ⊤ ∧ exitPoint U γ ∈ S)
    simp [hf, hfin, hpoint]
  · have hfη : exitTime U η = ⊤ := by
      by_contra h
      obtain ⟨s, hs⟩ := (exitTime_ne_top_iff U η).1 h
      have hfin' : exitTime U γ ≠ ⊤ := (exitTime_ne_top_iff U γ).2
        ⟨r+s, by simpa only [outsideTimes, Set.mem_ofPred_eq, η, continuationAt_apply] using hs⟩
      exact hfin hfin'
    change η ∈ exitEvent U S ↔ γ ∈ exitEvent U S
    simp [exitEvent, hfη, not_not.mp hfin]

def earlyExit {n : ℕ} (U : Set (Ambient n)) (r : Time) :
    Set (Path (Ambient n)) := {γ | exitTime U γ ≤ (r : ℝ≥0∞)}

def poleAverage {n : ℕ} (U S : Set (Ambient n)) (t : Time) (p : Ambient n) : ℝ≥0∞ :=
  ∫⁻ x, harmonicMeasure U x S ∂(euclideanWiener n p).map (fun γ => γ t)

private theorem continuation_exitEvent_mass {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) (p : Ambient n) (t : Time) :
    euclideanWiener n p (continuationAt t ⁻¹' exitEvent U S) = poleAverage U S t p := by
  let μ := euclideanWiener n p
  let ν := euclideanWiener n (0 : Ambient n)
  let E := exitEvent U S
  let F (γ : Path (Ambient n)) := (γ t, futurePath t γ)
  let B : Set (Ambient n × Path (Ambient n)) := (fun z => translatePath z.1 z.2) ⁻¹' E
  have hE : MeasurableSet E := measurableSet_exitEvent hU hS
  have hB : MeasurableSet B := measurable_translatePath hE
  have hf : Measurable (fun γ : Path (Ambient n) => γ t) := ContinuousMap.measurable_eval t
  have hg : Measurable (futurePath (E := Ambient n) t) :=
    measurable_futurePath_stopped measurable_const
  have hMap : μ.map F = (μ.map fun γ => γ t).prod ν := by
    have h := (indepFun_position_futurePath_euclideanWiener p t).map_prod_eq_prod_map_map
      hf.aemeasurable hg.aemeasurable
    simpa only [F, μ, ν, map_futurePath_euclideanWiener] using h
  change μ (F ⁻¹' B) = _
  rw [← Measure.map_apply (hf.prodMk hg) hB, hMap, Measure.prod_apply hB]
  apply lintegral_congr
  intro x
  have hT : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  change ν (translatePath x ⁻¹' E) = harmonicMeasure U x S
  change euclideanWiener n (0 : Ambient n) (translatePath x ⁻¹' E) = _
  rw [← Measure.map_apply hT hE, map_translatePath_euclideanWiener,
    harmonicMeasure_apply_eq_exitEvent x hU hS]

/-- Exit mass and the deterministic-time average of exit mass differ by at most the early
exit probability, in both directions. -/
theorem harmonicMeasure_le_poleAverage_add_earlyExit {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) (p : Ambient n) (t : Time) :
    harmonicMeasure U p S ≤ poleAverage U S t p + euclideanWiener n p (earlyExit U t) ∧
    poleAverage U S t p ≤ harmonicMeasure U p S + euclideanWiener n p (earlyExit U t) := by
  rw [harmonicMeasure_apply_eq_exitEvent p hU hS, ← continuation_exitEvent_mass hU hS p t]
  constructor
  · refine (measure_mono (t := (continuationAt t ⁻¹' exitEvent U S) ∪ earlyExit U t) ?_).trans
      (measure_union_le _ _)
    intro γ hγ
    by_cases hh : exitTime U γ ≤ (t : ℝ≥0∞)
    · exact Or.inr hh
    · exact Or.inl ((continuationAt_mem_exitEvent_iff hU γ (lt_of_not_ge hh)).2 hγ)
  · refine (measure_mono (t := exitEvent U S ∪ earlyExit U t) ?_).trans
      (measure_union_le _ _)
    intro γ hγ
    by_cases hh : exitTime U γ ≤ (t : ℝ≥0∞)
    · exact Or.inr hh
    · exact Or.inl ((continuationAt_mem_exitEvent_iff hU γ (lt_of_not_ge hh)).1 hγ)

private theorem harmonicMeasure_apply_le_one {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) (p : Ambient n) : harmonicMeasure U p S ≤ 1 := by
  rw [harmonicMeasure_apply_eq_exitEvent p hU hS, ← measure_univ (μ := euclideanWiener n p)]
  exact measure_mono (subset_univ _)

private theorem continuous_integral_translate {n : ℕ} {ν : Measure (Ambient n)}
    [IsProbabilityMeasure ν] (hν : ν ≪ volume) {f : Ambient n → ℝ}
    (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    Continuous (fun x => ∫ y, f (x + y) ∂ν) := by
  let a : Ambient n → ℝ := fun y => (ν.rnDeriv volume y).toReal
  have ha : Integrable a := by
    simpa [a] using (integrable_toReal_rnDeriv_mul_iff hν (f := fun _ => 1)).2
      (integrable_const (1 : ℝ))
  have hLoc : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).mono
    hf.aestronglyMeasurable (ae_of_all _ fun y => by simpa using hbound y)
  have hIntegrable {g : Ambient n → ℝ} (hg : Integrable g) (x : Ambient n) :
      Integrable (fun y => g y * f (x + y)) := by
    apply hg.mono (hg.aestronglyMeasurable.mul (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    exact ae_of_all _ (fun y => by
      change ‖g y * f (x + y)‖ ≤ ‖g y‖
      simpa only [norm_mul, mul_one] using
        (mul_le_mul_of_nonneg_left (hbound (x + y)) (norm_nonneg (g y))))
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨g, hgC, hgDist, hgCont, hg⟩ := ha.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε / 4 by positivity)
  let G (z : Ambient n) := ∫ y, g y * f (z + y)
  have hG : Continuous G := by
    have hgc : HasCompactSupport (fun y => g (-y)) := hgC.comp_homeomorph (Homeomorph.neg _)
    have h := hgc.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (hgCont.comp continuous_neg) hLoc
    convert h using 1
    funext z
    change G z = ∫ y, g (-y) * f (z - y)
    rw [← integral_neg_eq_self]
    simp [G, sub_neg_eq_add]
  have hApprox (z : Ambient n) : dist (∫ y, f (z + y) ∂ν) (G z) ≤ ε / 4 := by
    rw [← integral_toReal_rnDeriv_mul hν, Real.dist_eq]
    change ‖(∫ y, a y * f (z + y)) - ∫ y, g y * f (z + y)‖ ≤ _
    rw [← integral_sub (hIntegrable ha z) (hIntegrable hg z)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (ha.sub hg).norm ?_).trans hgDist)
    exact ae_of_all _ fun y => by
      simp only [Pi.sub_apply, ← sub_mul, norm_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound (z + y)) (norm_nonneg (a y - g y))
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 hG.continuousAt (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  calc
    _ ≤ dist (∫ y, f (z + y) ∂ν) (G z) + dist (G z) (G x) +
        dist (G x) (∫ y, f (x + y) ∂ν) := dist_triangle4 _ _ _ _
    _ < ε := by
      have hzx := hApprox z
      have hxx := hApprox x
      rw [dist_comm (∫ y, f (x + y) ∂ν)] at hxx
      linarith [hδG hz]

/-- Positive deterministic-time averaging of Brownian exit probabilities is continuous. -/
theorem continuous_poleAverage_toReal {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) {t : Time} (ht : t ≠ 0) :
    Continuous (fun p : Ambient n => (poleAverage U S t p).toReal) := by
  let ν := (euclideanWiener n (0 : Ambient n)).map (fun w : Path (Ambient n) => w t)
  let f (z : Ambient n) := (harmonicMeasure U z S).toReal
  have hμ : Measurable (fun z : Ambient n => harmonicMeasure U z S) :=
    measurable_harmonicMeasure_apply hU hS
  have hf : Measurable f := hμ.ennreal_toReal
  have hb (z : Ambient n) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hz := harmonicMeasure_apply_le_one hU hS z
    simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top hz
  have hev : Measurable (fun w : Path (Ambient n) => w t) := ContinuousMap.measurable_eval t
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance
  have hν : ν ≪ volume := (wiener_eval_absolutelyContinuous (0 : Ambient n) ht).1
  convert continuous_integral_translate hν hf hb using 1
  funext p
  have hmp : Measurable (translatePath p) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  have hMap : (euclideanWiener n p).map (fun w : Path (Ambient n) => w t) =
      ν.map (fun z => p + z) := by
    conv_lhs => rw [← map_translatePath_euclideanWiener p, Measure.map_map hev hmp]
    dsimp only [ν]
    have hAdd : Measurable (fun z : Ambient n => p + z) := measurable_const.add measurable_id
    rw [Measure.map_map hAdd hev]
    congr 1
    funext w
    exact translatePath_apply p w t
  rw [poleAverage, ← integral_toReal hμ.aemeasurable (ae_of_all _ fun x =>
    (harmonicMeasure_apply_le_one hU hS x).trans_lt ENNReal.one_lt_top), hMap]
  exact integral_map (measurable_const.add measurable_id).aemeasurable hf.aestronglyMeasurable

private def orthogonalPath {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (γ : Path (Ambient n)) : Path (Ambient n) :=
  ⟨fun t => L (γ t), L.continuous.comp γ.continuous⟩

private theorem measurable_orthogonalPath {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    Measurable (orthogonalPath L) := ContinuousMap.measurable_iff_eval.2 fun t =>
  L.continuous.measurable.comp (ContinuousMap.measurable_eval t)

private theorem map_orthogonalPath {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (p : Ambient n) :
    (euclideanWiener n p).map (orthogonalPath L) = euclideanWiener n (L p) := by
  let rows : Fin n → Ambient n := fun i => L.symm (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hrows : Orthonormal ℝ rows := by
    classical
    simp only [orthonormal_iff_ite, rows, LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have hProj (x : Ambient n) : rowProjection rows x = L x := by
    ext i
    rw [rowProjection_apply]
    change inner ℝ (L.symm (EuclideanSpace.basisFun (Fin n) ℝ i)) x = (L x) i
    rw [← L.inner_map_map (L.symm _) x, L.apply_symm_apply, EuclideanSpace.basisFun_inner]
  have hPath : rowProjectionPath rows = orthogonalPath L := by
    funext γ
    apply ContinuousMap.ext
    intro t
    exact hProj (γ t)
  simpa only [hPath, hProj] using map_rowProjectionPath_euclideanWiener hrows p

/-- Apply a linear isometry to displacement from the center. -/
def rotateAbout {n : ℕ} (p : Ambient n) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x : Ambient n) : Ambient n := p + L (x - p)

theorem continuous_rotateAbout {n : ℕ} (p : Ambient n)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Continuous (rotateAbout p L) :=
  continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))

theorem rotateAbout_dist {n : ℕ} (p x : Ambient n)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : dist (rotateAbout p L x) p = dist x p := by
  rw [rotateAbout, dist_eq_norm, dist_eq_norm, add_comm p, add_sub_cancel_right, L.norm_map]

private def rotatePathAbout {n : ℕ} (p : Ambient n) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    Path (Ambient n) → Path (Ambient n) := translatePath p ∘ orthogonalPath L ∘ translatePath (-p)

private theorem rotatePathAbout_apply {n : ℕ} (p : Ambient n)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (γ : Path (Ambient n)) (t : Time) :
    rotatePathAbout p L γ t = rotateAbout p L (γ t) := by
  simp [rotatePathAbout, rotateAbout, orthogonalPath, sub_eq_add_neg, add_comm (-p)]

private theorem map_rotatePathAbout {n : ℕ} (p : Ambient n) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    (euclideanWiener n p).map (rotatePathAbout p L) = euclideanWiener n p := by
  have hMeas (x : Ambient n) : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [rotatePathAbout, ← Measure.map_map (hMeas p) ((measurable_orthogonalPath L).comp (hMeas (-p))),
    ← Measure.map_map (measurable_orthogonalPath L) (hMeas (-p)),
    map_translatePath_euclideanWiener_add, neg_add_cancel, map_orthogonalPath, map_zero,
    map_translatePath_euclideanWiener]

/-- The centered ball exit law is invariant under isometries fixing the center. -/
theorem harmonicMeasure_ball_rotate {n : ℕ} (p : Ambient n)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (r : ℝ) {V : Set (Ambient n)} (hV : MeasurableSet V) :
    harmonicMeasure (Metric.ball p r) p (rotateAbout p L ⁻¹' V) =
      harmonicMeasure (Metric.ball p r) p V := by
  let D := Metric.ball p r
  let F := rotatePathAbout p L
  have hD : IsOpen D := Metric.isOpen_ball
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun t => by
    simp only [F, rotatePathAbout_apply]
    exact (continuous_rotateAbout p L).measurable.comp (ContinuousMap.measurable_eval t)
  have hτ (γ : Path (Ambient n)) : exitTime D (F γ) = exitTime D γ := by
    have hOut : outsideTimes D (F γ) = outsideTimes D γ := by
      ext t
      simp [outsideTimes, F, D, rotatePathAbout_apply, rotateAbout_dist]
    unfold exitTime
    rw [hOut]
  have hPoint (γ : Path (Ambient n)) : exitPoint D (F γ) = rotateAbout p L (exitPoint D γ) := by
    unfold exitPoint
    rw [hτ]
    exact rotatePathAbout_apply p L γ _
  rw [harmonicMeasure_apply_eq_exitEvent p hD (hV.preimage (continuous_rotateAbout p L).measurable),
    harmonicMeasure_apply_eq_exitEvent p hD hV]
  conv_rhs => rw [← map_rotatePathAbout p L]
  rw [Measure.map_apply hF (measurableSet_exitEvent hD hV)]
  congr 1
  ext γ
  change (exitTime D γ ≠ ⊤ ∧ rotateAbout p L (exitPoint D γ) ∈ V) ↔
    (exitTime D (F γ) ≠ ⊤ ∧ exitPoint D (F γ) ∈ V)
  rw [hτ, hPoint]

/-- Every point of the centered sphere lies in the support of the ball's exit law. -/
theorem sphere_subset_support_harmonicMeasure_ball {n : ℕ} (hn : 0 < n)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) :
    Metric.sphere p r ⊆ (harmonicMeasure (Metric.ball p r) p).support := by
  let μ := harmonicMeasure (Metric.ball p r) p
  have : Nontrivial (Ambient n) := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure hn p
    Metric.isOpen_ball Metric.isBounded_ball
  have hμ : Metric.sphere p r ∈ ae μ := by
    change μ (Metric.sphere p r)ᶜ = 0
    rw [← frontier_ball p hr.ne']
    exact harmonicMeasure_frontier_compl Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hs : μ.support ⊆ Metric.sphere p r := Measure.support_subset_of_isClosed
    Metric.isClosed_sphere hμ
  obtain ⟨q, _, hq⟩ := μ.nonempty_inter_support_of_pos (show 0 < μ Set.univ by simp)
  intro x hx
  have hnorm : ‖q - p‖ = ‖x - p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, Metric.mem_sphere.mp (hs hq), Metric.mem_sphere.mp hx]
  let L := Submodule.reflection (ℝ ∙ ((q - p) - (x - p)))ᗮ
  have hL : rotateAbout p L q = x := by
    rw [rotateAbout, show L (q - p) = x - p from Submodule.reflection_sub hnorm]
    abel
  rw [Measure.support_eq_forall_isOpen]
  intro V hxV hV
  have hqV : q ∈ rotateAbout p L ⁻¹' V := by simpa only [mem_preimage, hL] using hxV
  have hp := (Measure.mem_support_iff_forall q).1 hq (rotateAbout p L ⁻¹' V)
    ((hV.preimage (continuous_rotateAbout p L)).mem_nhds hqV)
  change 0 < μ V
  rwa [harmonicMeasure_ball_rotate p L r hV.measurableSet] at hp

private theorem exists_small_earlyExit_ball {n : ℕ} {r : ℝ} (hr : 0 < r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : Time, 0 < t ∧ euclideanWiener n 0 (earlyExit (Metric.ball 0 r) t) < ε := by
  let μ := euclideanWiener n (0 : Ambient n)
  let t (j : ℕ) : Time := 1 / ((j : Time) + 1)
  let B := Metric.ball (0 : Ambient n) r
  let A (j : ℕ) := earlyExit B (t j)
  have ht : ∀ j, 0 < t j := fun j => by dsimp [t]; positivity
  have hT : Tendsto (fun j : ℕ => (t j : ℝ≥0∞)) atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h₀ : Tendsto t atTop (𝓝 0) := NNReal.tendsto_coe.1 (by simpa [t] using h)
    simpa only [Function.comp_def, ENNReal.coe_zero] using
      (ENNReal.continuous_coe.tendsto (0 : Time)).comp h₀
  have hAnti : Antitone A := by
    intro i j hij γ hγ
    change exitTime B γ ≤ (t j : ℝ≥0∞) at hγ
    change exitTime B γ ≤ (t i : ℝ≥0∞)
    apply hγ.trans
    rw [ENNReal.coe_le_coe]
    have hNat : (i : Time) ≤ (j : Time) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add hNat (le_refl (1 : Time)))
  have hμ : μ (⋂ j, A j) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [euclideanWiener_ae_start (0 : Ambient n)] with γ hγ
    intro hAll
    have h0 : exitTime B γ ≤ 0 := ge_of_tendsto' hT fun j => Set.mem_iInter.1 hAll j
    obtain ⟨v, hv, hout⟩ := (exitTime_le_iff_exists Metric.isOpen_ball γ 0).1 (by simpa using h0)
    rw [nonpos_iff_eq_zero.mp hv, hγ] at hout
    exact hout (Metric.mem_ball_self hr)
  rw [hAnti.measure_iInter (fun j => (isClosed_exitTime_le Metric.isOpen_ball (t j)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩] at hμ
  obtain ⟨j, hj⟩ := (iInf_lt_iff.1 (hμ ▸ hε : (⨅ j, μ (A j)) < ε))
  exact ⟨t j, ht j, hj⟩

private theorem earlyExit_le_centered_ball {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    {p q : Ambient n} {r : ℝ} (hUball : Metric.ball p (r + r) ⊆ U)
    (hq : dist q p < r) (t : Time) :
    euclideanWiener n q (earlyExit U t) ≤
      euclideanWiener n 0 (earlyExit (Metric.ball (0 : Ambient n) r) t) := by
  have hMeas : Measurable (translatePath q) := measurable_translatePath.comp
    (measurable_const.prodMk measurable_id)
  rw [← map_translatePath_euclideanWiener q,
    Measure.map_apply hMeas (show MeasurableSet (earlyExit U t) from
      (isClosed_exitTime_le hU t).measurableSet)]
  apply measure_mono
  intro γ hγ
  obtain ⟨s, hs, hout⟩ := (exitTime_le_iff_exists hU (translatePath q γ) t).1 hγ
  refine (exitTime_le_iff_exists Metric.isOpen_ball γ t).2 ⟨s, hs, ?_⟩
  intro hb
  apply hout (hUball ?_)
  simp only [translatePath_apply, Metric.mem_ball] at hb ⊢
  calc
    dist (q + γ s) p ≤ dist (q + γ s) q + dist q p := dist_triangle _ _ _
    _ < r + r := by
      have hd : dist (q + γ s) q = dist (γ s) 0 := by
        rw [dist_eq_norm, dist_eq_norm, add_comm q, add_sub_cancel_right, sub_zero]
      rw [hd]
      exact add_lt_add hb hq

private theorem dist_harmonicMeasure_poleAverage {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) (p : Ambient n) (t : Time) :
    dist (harmonicMeasure U p S).toReal (poleAverage U S t p).toReal ≤
      (euclideanWiener n p (earlyExit U t)).toReal := by
  obtain ⟨h₁, h₂⟩ := harmonicMeasure_le_poleAverage_add_earlyExit hU hS p t
  have hA : poleAverage U S t p ≠ ⊤ := by
    rw [← continuation_exitEvent_mass hU hS p t]
    exact measure_ne_top _ _
  have hB : harmonicMeasure U p S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (harmonicMeasure_apply_le_one hU hS p)
  have hC : euclideanWiener n p (earlyExit U t) ≠ ⊤ := measure_ne_top _ _
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hC⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hC⟩) h₂
  rw [ENNReal.toReal_add hA hC] at h₁'
  rw [ENNReal.toReal_add hB hC] at h₂'
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a fixed Borel exit target, exit probability is continuous in every interior pole. -/
theorem continuousOn_harmonicMeasure_toReal {n : ℕ} {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S) :
    ContinuousOn (fun p : Ambient n => (harmonicMeasure U p S).toReal) U := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hRU' : Metric.ball p (r + r) ⊆ U := by
    convert hRU using 2
    dsimp [r]
    ring
  obtain ⟨t, ht, hEarly⟩ := exists_small_earlyExit_ball (n := n) hr
    (ENNReal.ofReal_pos.mpr (show 0 < ε / 4 by positivity))
  have hErr (q : Ambient n) (hq : dist q p < r) :
      dist (harmonicMeasure U q S).toReal (poleAverage U S t q).toReal ≤ ε / 4 := by
    refine (dist_harmonicMeasure_poleAverage hU hS q t).trans ?_
    have hm := (earlyExit_le_centered_ball hU hRU' hq t).trans hEarly.le
    simpa [ENNReal.toReal_ofReal (show 0 ≤ ε / 4 by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hCont := (continuous_poleAverage_toReal hU hS ht.ne').continuousAt (x := p)
  obtain ⟨δ, hδ, hg⟩ := Metric.continuousAt_iff.1 hCont (ε / 4) (by positivity)
  refine ⟨min r δ, lt_min hr hδ, fun q _ hq => ?_⟩
  have hqp := hErr q (hq.trans_le (min_le_left _ _))
  have hpq := hErr p (by simpa using hr)
  have hgqp := hg (hq.trans_le (min_le_right _ _))
  calc
    _ ≤ dist (harmonicMeasure U q S).toReal (poleAverage U S t q).toReal +
        dist (poleAverage U S t q).toReal (poleAverage U S t p).toReal +
        dist (poleAverage U S t p).toReal (harmonicMeasure U p S).toReal := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm] at hpq; linarith

/-- Brownian paths started outside an open domain exit at time zero. -/
theorem finiteExit_extend_to_exterior {n : ℕ} {U : Set (Ambient n)} (hU : IsOpen U)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤) (x : Ambient n) :
    ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤ := by
  by_cases hx : x ∈ U
  · exact hFin x hx
  · filter_upwards [euclideanWiener_ae_start x] with γ hγ
    have hle := (exitTime_le_iff_exists hU γ 0).2 ⟨0, le_rfl, hγ ▸ hx⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

private theorem exists_ball_harmonicMeasure_null {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x : Ambient n, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {p : Ambient n} (hp : p ∈ U) (hZero : harmonicMeasure U p S = 0) :
    ∃ R > 0, Metric.ball p R ⊆ {x | x ∈ U ∧ harmonicMeasure U x S = 0} := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
  refine ⟨R, hR, fun q hq => ⟨hRU hq, ?_⟩⟩
  by_cases hqp : q = p
  · simpa [hqp] using hZero
  let r := dist q p
  have hr : 0 < r := dist_pos.mpr hqp
  have hrR : r < R := hq
  let B := Metric.ball p r
  have hBU : B ⊆ U := (Metric.ball_subset_ball hrR.le).trans hRU
  have hSphere := sphere_subset_support_harmonicMeasure_ball hn p hr
  have hqSupp : q ∈ (harmonicMeasure B p).support := hSphere (Metric.mem_sphere.mpr rfl)
  have hμ : ∀ᵐ x ∂harmonicMeasure B p, harmonicMeasure U x S = 0 := by
    have h := harmonicMeasure_nested_apply_of_ae_finite p Metric.isOpen_ball hU hBU hFin hS
    rw [hZero] at h
    exact (lintegral_eq_zero_iff (measurable_harmonicMeasure_apply hU hS)).1 h.symm
  by_contra hq0
  have hqBound := harmonicMeasure_apply_le_one hU hS q
  have hqPos : 0 < (harmonicMeasure U q S).toReal := ENNReal.toReal_pos hq0
    (ne_top_of_le_ne_top ENNReal.one_ne_top hqBound)
  have hc := (Metric.continuousOn_iff.1 (continuousOn_harmonicMeasure_toReal hU hS)) q (hRU hq)
  obtain ⟨δ, hδ, hProp⟩ := hc ((harmonicMeasure U q S).toReal) hqPos
  let V := Metric.ball q δ ∩ U
  have hV : V ∈ 𝓝 q := (Metric.isOpen_ball.inter hU).mem_nhds
    ⟨Metric.mem_ball_self hδ, hRU hq⟩
  have hMass := (Measure.mem_support_iff_forall q).1 hqSupp V hV
  have hMass0 : harmonicMeasure B p V = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hμ] with x hx
    rintro ⟨hxBall, hxU⟩
    have hh := hProp x hxU hxBall
    rw [hx, ENNReal.toReal_zero, dist_comm, Real.dist_eq, sub_zero, abs_of_pos hqPos] at hh
    exact lt_irrefl _ hh
  rw [hMass0] at hMass
  exact lt_irrefl _ hMass

/-- A Borel target of zero exit mass at one interior pole has zero exit mass at every interior pole
of the same open preconnected domain, provided that Brownian exit is a.s. finite. -/
theorem harmonicMeasure_null_of_pole {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hConn : IsPreconnected U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {p q : Ambient n} (hp : p ∈ U) (hq : q ∈ U) (hZero : harmonicMeasure U p S = 0) :
    harmonicMeasure U q S = 0 := by
  let Z : Set (Ambient n) := {x | x ∈ U ∧ harmonicMeasure U x S = 0}
  let P : Set (Ambient n) := {x | x ∈ U ∧ harmonicMeasure U x S ≠ 0}
  have hZ : IsOpen Z := Metric.isOpen_iff.2 fun z hz =>
    exists_ball_harmonicMeasure_null hn hU hS (finiteExit_extend_to_exterior hU hFin) hz.1 hz.2
  have hP : IsOpen P := by
    apply Metric.isOpen_iff.2
    rintro z ⟨hzU, hz0⟩
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hzU
    have hzPos : 0 < (harmonicMeasure U z S).toReal := ENNReal.toReal_pos hz0
      (ne_top_of_le_ne_top ENNReal.one_ne_top (harmonicMeasure_apply_le_one hU hS z))
    obtain ⟨δ, hδ, hProp⟩ := Metric.continuousOn_iff.1 (continuousOn_harmonicMeasure_toReal hU hS)
      z hzU _ hzPos
    refine ⟨min R δ, lt_min hR hδ, fun y hy => ?_⟩
    have hyDist := Metric.mem_ball.1 hy
    have hyU := hRU (Metric.mem_ball.2 (hyDist.trans_le (min_le_left _ _)))
    refine ⟨hyU, fun hy0 => ?_⟩
    have hh := hProp y hyU (hyDist.trans_le (min_le_right _ _))
    rw [hy0, ENNReal.toReal_zero, dist_comm, Real.dist_eq, sub_zero, abs_of_pos hzPos] at hh
    exact lt_irrefl _ hh
  have hZP : Disjoint Z P := Set.disjoint_left.2 fun _ hz hy => hy.2 hz.2
  have hCover : U ⊆ Z ∪ P := fun x hx => by
    by_cases h : harmonicMeasure U x S = 0
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hAll := hConn.subset_left_of_subset_union hZ hP hZP hCover ⟨p, hp, hp, hZero⟩
  exact (hAll hq).2

/-- Actual Brownian first-exit laws at two interior poles of an open preconnected domain
are mutually absolutely continuous when exits are a.s. finite. -/
theorem harmonicMeasure_mutuallyAbsolutelyContinuous_of_poles {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hConn : IsPreconnected U)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {p q : Ambient n} (hp : p ∈ U) (hq : q ∈ U) :
    (harmonicMeasure U p ≪ harmonicMeasure U q) ∧ (harmonicMeasure U q ≪ harmonicMeasure U p) :=
  ⟨Measure.AbsolutelyContinuous.mk fun _ hS h => harmonicMeasure_null_of_pole hn hU hConn hS hFin hq hp h,
   Measure.AbsolutelyContinuous.mk fun _ hS h => harmonicMeasure_null_of_pole hn hU hConn hS hFin hp hq h⟩

/-- On an open window where two domains agree, their actual harmonic measures have the same
Borel null sets on the common boundary, for every choice of interior poles. -/
theorem harmonicMeasure_common_window_null_iff {n : ℕ} (hn : 0 < n)
    {U V W S : Set (Ambient n)} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V)
    (hUF : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    (hVF : ∀ x ∈ V, ∀ᵐ γ ∂euclideanWiener n x, exitTime V γ ≠ ⊤)
    (hWindow : U ∩ W = V ∩ W) (hS : MeasurableSet S)
    (hSW : S ⊆ W) (hSU : S ⊆ Uᶜ) (hSV : S ⊆ Vᶜ)
    {p q : Ambient n} (hp : p ∈ U) (hq : q ∈ V) :
    harmonicMeasure U p S = 0 ↔ harmonicMeasure V q S = 0 := by
  constructor
  · intro h
    apply harmonicMeasure_local_null hV hW hS hSW hq
    rw [← hWindow]
    intro x hx
    have hZero := harmonicMeasure_null_of_pole hn hU hUC hS hUF hp hx.1 h
    exact le_antisymm ((harmonicMeasure_le_of_target_subset_compl x (hU.inter hW) hU
      inter_subset_left (finiteExit_extend_to_exterior hU hUF) hS hSU).trans hZero.le) bot_le
  · intro h
    apply harmonicMeasure_local_null hU hW hS hSW hp
    rw [hWindow]
    intro x hx
    have hZero := harmonicMeasure_null_of_pole hn hV hVC hS hVF hq hx.1 h
    exact le_antisymm ((harmonicMeasure_le_of_target_subset_compl x (hV.inter hW) hV
      inter_subset_left (finiteExit_extend_to_exterior hV hVF) hS hSV).trans hZero.le) bot_le

/-- Restrictions of the two actual Brownian exit laws to a Borel common boundary patch
are mutually absolutely continuous. -/
theorem harmonicMeasure_common_window_mutuallyAbsolutelyContinuous {n : ℕ} (hn : 0 < n)
    {U V W S : Set (Ambient n)} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V)
    (hUF : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    (hVF : ∀ x ∈ V, ∀ᵐ γ ∂euclideanWiener n x, exitTime V γ ≠ ⊤)
    (hWindow : U ∩ W = V ∩ W) (hS : MeasurableSet S)
    (hSW : S ⊆ W) (hSU : S ⊆ Uᶜ) (hSV : S ⊆ Vᶜ)
    {p q : Ambient n} (hp : p ∈ U) (hq : q ∈ V) :
    ((harmonicMeasure U p).restrict S ≪ (harmonicMeasure V q).restrict S) ∧
      ((harmonicMeasure V q).restrict S ≪ (harmonicMeasure U p).restrict S) := by
  have hNull (T : Set (Ambient n)) (hT : MeasurableSet T) :
      (harmonicMeasure U p).restrict S T = 0 ↔ (harmonicMeasure V q).restrict S T = 0 := by
    rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
    exact harmonicMeasure_common_window_null_iff hn hU hV hW hUC hVC hUF hVF hWindow
      (hT.inter hS) (inter_subset_right.trans hSW) (inter_subset_right.trans hSU)
      (inter_subset_right.trans hSV) hp hq
  exact ⟨Measure.AbsolutelyContinuous.mk fun T hT => (hNull T hT).2,
    Measure.AbsolutelyContinuous.mk fun T hT => (hNull T hT).1⟩

end

end Harmonic
