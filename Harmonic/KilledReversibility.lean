module

public import Harmonic.NestedExit
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Reversibility of killed Euclidean Brownian motion

Reverse the path on a fixed time interval, taking its terminal point as
the new pole. Centered reversed increments have the same stopped Wiener law.
Lebesgue translation invariance then gives symmetry of killed transitions
and occupation in any open domain.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace Harmonic

noncomputable section

/-- Reverse on `[0,t]`, subtract the old terminal point, and stop at time `t`. -/
def reversedPast {E : Type*} [NormedAddCommGroup E] (t : Time) (w : Path E) : Path E :=
  ⟨fun s ↦ w (t - min s t) - w t, by fun_prop⟩

@[simp] theorem reversedPast_apply {E : Type*} [NormedAddCommGroup E]
    (t s : Time) (w : Path E) : reversedPast t w s = w (t - min s t) - w t := rfl

theorem measurable_reversedPast {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (t : Time) :
    Measurable (reversedPast (E := E) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (ContinuousMap.measurable_eval (t - min s t)).sub (ContinuousMap.measurable_eval t)

private theorem measurable_stoppedPast_borel {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (t : Time) :
    Measurable (stoppedPast (E := E) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s ↦ ContinuousMap.measurable_eval (min s t)

private lemma scalar_path_measure_eq_of_eval_laws {μ ν : Measure (Path ℝ)}
    [IsFiniteMeasure ν]
    (h : ∀ I : Finset Time,
      μ.map (fun w : Path ℝ => I.restrict fun s => w s) =
        ν.map (fun w : Path ℝ => I.restrict fun s => w s)) : μ = ν := by
  let eval : Path ℝ → Time → ℝ := fun w s => w s
  have hm : Measurable eval := .of_eval fun s => ContinuousMap.measurable_eval s
  let P (I : Finset Time) := ν.map (fun w : Path ℝ => I.restrict fun s => w s)
  have (I : Finset Time) : IsFiniteMeasure (P I) := ν.isFiniteMeasure_map _
  have hμ : IsProjectiveLimit (μ.map eval) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    exact h I
  have hν : IsProjectiveLimit (ν.map eval) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    rfl
  have hmap := hμ.unique hν
  ext S hS
  have hc : MeasurableSpace.comap eval inferInstance = ContinuousMap.measurableSpace := by
    rw [MeasurableSpace.comap_process_pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  have hSc : MeasurableSet[MeasurableSpace.comap eval inferInstance] S := by
    rw [hc]
    exact hS
  obtain ⟨V, hV, rfl⟩ := hSc
  rw [← Measure.map_apply hm hV, ← Measure.map_apply hm hV, hmap]

private lemma gaussian_restrict_law_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Time → Ω → ℝ}
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y μ)
    (hmean : ∀ s, (∫ w, X s w ∂μ) = ∫ w, Y s w ∂μ)
    (hcov : ∀ s r, cov[X s, X r; μ] = cov[Y s, Y r; μ]) (I : Finset Time) :
    μ.map (fun w => I.restrict (X · w)) = μ.map (fun w => I.restrict (Y · w)) := by
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  change (μ.map (fun w => I.restrict (X · w))).map (MeasurableEquiv.toLp 2 _) =
    (μ.map (fun w => I.restrict (Y · w))).map (MeasurableEquiv.toLp 2 _)
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hX.hasGaussianLaw I).isGaussian_map
  have := (hY.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · have mean (Z : Time → Ω → ℝ) (hZ : IsGaussianProcess Z μ) :
        (∫ x, id x ∂((μ.map (fun w => I.restrict (Z · w))).map
          (PiLp.continuousLinearEquiv 2 ℝ _).symm)) =
          WithLp.toLp 2 (fun i : I => ∫ w, Z i w ∂μ) := by
      have hread : AEMeasurable (fun w => I.restrict (Z · w)) μ :=
        .of_eval fun i => hZ.aemeasurable i
      rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
        integral_map hread (by fun_prop)]
      simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm]
      congr with i
      exact eval_integral (fun j : I => (hZ.hasGaussianLaw_eval j).integrable) i
    rw [mean X hX, mean Y hY]
    congr with i
    exact hmean i
  · simp only [PiLp.coe_symm_continuousLinearEquiv, Finset.restrict_def]
    have hm : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by fun_prop
    rw [hm.aemeasurable.map_map_of_aemeasurable
        (.of_eval fun i : I => hX.aemeasurable i),
      hm.aemeasurable.map_map_of_aemeasurable
        (.of_eval fun i : I => hY.aemeasurable i)]
    ext x y
    simp only [Function.comp_def]
    rw [covarianceBilin_apply_pi (X := fun i : I => X i)
        (fun i => (hX.hasGaussianLaw_eval i).memLp_two),
      covarianceBilin_apply_pi (X := fun i : I => Y i)
        (fun i => (hY.hasGaussianLaw_eval i).memLp_two)]
    simp_rw [hcov]

/-- The reverse increments of Brownian motion have the law of the stopped past. -/
theorem map_reversedPast_wiener (t : Time) :
    wienerMeasure.map (reversedPast t) = wienerMeasure.map (stoppedPast t) := by
  classical
  let B (s : Time) (w : Path ℝ) := w s
  let X (s : Time) (w : Path ℝ) := w (t - min s t) - w t
  let Y (s : Time) (w : Path ℝ) := w (min s t)
  have hB : IsPreBrownianReal B wienerMeasure := isBrownianReal_wiener.toIsPreBrownianReal
  have hG := hB.isGaussianProcess
  have hX : IsGaussianProcess X wienerMeasure := by
    apply hG.of_isGaussianProcess
    intro s
    exact ⟨{t - min s t, t},
      { toFun p := p ⟨t - min s t, by simp⟩ - p ⟨t, by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun _ => rfl⟩
  have hY : IsGaussianProcess Y wienerMeasure := hG.comp_right (fun s => min s t)
  have hmean (s : Time) : (∫ w, X s w ∂wienerMeasure) = ∫ w, Y s w ∂wienerMeasure := by
    change (∫ w, B (t - min s t) w - B t w ∂wienerMeasure) = ∫ w, B (min s t) w ∂wienerMeasure
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, hB.integral_eval, sub_zero]
  have hcov (s r : Time) : cov[X s, X r; wienerMeasure] = cov[Y s, Y r; wienerMeasure] := by
    change cov[fun w => B (t - min s t) w - B t w,
      fun w => B (t - min r t) w - B t w; wienerMeasure] =
        cov[B (min s t), B (min r t); wienerMeasure]
    rw [covariance_fun_sub_fun_sub (hG.hasGaussianLaw_eval _).memLp_two
      (hG.hasGaussianLaw_eval _).memLp_two (hG.hasGaussianLaw_eval _).memLp_two
      (hG.hasGaussianLaw_eval _).memLp_two]
    simp only [hB.covariance_eval, min_eq_left (tsub_le_self : t - min s t ≤ t),
      min_eq_right (tsub_le_self : t - min r t ≤ t), min_self]
    have hleft := min_le_right s t
    have hright := min_le_right r t
    rcases le_total (min s t) (min r t) with h | h
    · rw [min_eq_left h, min_eq_right (tsub_le_tsub_left h t), NNReal.coe_sub hleft]
      ring
    · rw [min_eq_right h, min_eq_left (tsub_le_tsub_left h t), NNReal.coe_sub hright]
      ring
  apply scalar_path_measure_eq_of_eval_laws
  intro I
  have he : Measurable (fun w : Path ℝ => I.restrict fun s => w s) :=
    .of_eval fun s => ContinuousMap.measurable_eval (s : Time)
  rw [Measure.map_map he (measurable_reversedPast t), Measure.map_map he (measurable_stoppedPast_borel t)]
  exact gaussian_restrict_law_eq hX hY hmean hcov I

/-- Reversed Euclidean increments have the distribution of the stopped Wiener path. -/
theorem map_reversedPast_euclideanWiener (n : ℕ) (t : Time) :
    (euclideanWiener n 0).map (reversedPast t) = (euclideanWiener n 0).map (stoppedPast t) := by
  let revCoord : ScalarPaths n → ScalarPaths n := fun w i ↦ reversedPast t (w i)
  let stopCoord : ScalarPaths n → ScalarPaths n := fun w i ↦ stoppedPast t (w i)
  have hmRev : Measurable revCoord :=
    .of_eval fun i ↦ (measurable_reversedPast t).comp (measurable_pi_apply i)
  have hmStop : Measurable stopCoord :=
    .of_eval fun i ↦ (measurable_stoppedPast_borel t).comp (measurable_pi_apply i)
  have hRev : reversedPast t ∘ assemblePaths (0 : Ambient n) =
      assemblePaths 0 ∘ revCoord := by
    funext w
    ext s i
    simp [assemblePaths_coordinate, revCoord, PiLp.sub_apply]
  have hStop : stoppedPast t ∘ assemblePaths (0 : Ambient n) =
      assemblePaths 0 ∘ stopCoord := by
    funext w
    ext s i
    simp [assemblePaths_coordinate, stopCoord]
  have hMap : (coordinateWiener n).map revCoord = (coordinateWiener n).map stopCoord := by
    rw [coordinateWiener_eq_pi,
      Measure.pi_map_pi (fun _ ↦ (measurable_reversedPast t).aemeasurable),
      Measure.pi_map_pi (fun _ ↦ (measurable_stoppedPast_borel t).aemeasurable),
      map_reversedPast_wiener t]
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_reversedPast t)
    (measurable_assemblePaths 0), Measure.map_map (measurable_stoppedPast_borel t)
    (measurable_assemblePaths 0), hRev, hStop,
    ← Measure.map_map (measurable_assemblePaths 0) hmRev,
    ← Measure.map_map (measurable_assemblePaths 0) hmStop, hMap]

theorem lt_exitTime_iff_forall {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (w : Path (Ambient n)) (t : Time) :
    (t : ℝ≥0∞) < exitTime D w ↔ ∀ s ≤ t, w s ∈ D := by
  simp only [lt_iff_not_ge, exitTime_le_iff_exists hD w t, not_exists, not_and, not_not]

/-- The path payoff at a deterministic time, set to zero at and after exit. -/
def killedPayoff {n : ℕ} (D : Set (Ambient n)) (g : Ambient n → ℝ≥0∞)
    (t : Time) (w : Path (Ambient n)) : ℝ≥0∞ :=
  if (t : ℝ≥0∞) < exitTime D w then g (w t) else 0

theorem measurable_killedPayoff {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : Time × Path (Ambient n) ↦ killedPayoff D g p.1 p.2) := by
  unfold killedPayoff
  exact Measurable.ite (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
    ((measurable_exitTime hD).comp measurable_snd))
    (hg.comp (continuous_eval.measurable.comp
      (measurable_snd.prodMk measurable_fst))) measurable_const

/-- The killed transition operator on nonnegative measurable functions. -/
def killedTransition {n : ℕ} (D : Set (Ambient n)) (t : Time) (g : Ambient n → ℝ≥0∞)
    (x : Ambient n) : ℝ≥0∞ :=
  ∫⁻ w, killedPayoff D g t w ∂euclideanWiener n x

theorem measurable_killedTransition {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : Time × Ambient n ↦ killedTransition D p.1 g p.2) := by
  let μ := euclideanWiener n 0
  have hm : Measurable (fun q : (Time × Ambient n) × Path (Ambient n) ↦
      killedPayoff D g q.1.1 (translatePath q.1.2 q.2)) :=
    (measurable_killedPayoff hD hg).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_translatePath.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)))
  convert hm.lintegral_prod_right' (ν := μ) using 1
  funext p
  have hF : Measurable (killedPayoff D g p.1) :=
    (measurable_killedPayoff hD hg).comp (measurable_const.prodMk measurable_id)
  have hTranslate : Measurable (translatePath p.2) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [killedTransition, ← map_translatePath_euclideanWiener p.2, lintegral_map hF hTranslate]

private theorem past_survives_reversed_iff {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (t : Time) (x : Ambient n) (w r : Path (Ambient n))
    (hr : ∀ s, r s = w (t - min s t) - w t) :
    (t : ℝ≥0∞) < exitTime D (translatePath x w) ↔
      (t : ℝ≥0∞) < exitTime D (translatePath (x + w t) r) := by
  simp only [lt_exitTime_iff_forall hD, translatePath_apply]
  have hvalue (s : Time) (hs : s ≤ t) : x + w t + r s = x + w (t - s) := by
    rw [hr, min_eq_left hs]
    abel
  constructor
  · intro h s hs
    rw [hvalue s hs]
    exact h (t - s) tsub_le_self
  · intro h s hs
    simpa only [hvalue (t - s) tsub_le_self, tsub_tsub_cancel_of_le hs] using
      h (t - s) tsub_le_self

private def killedEndpointWeight {n : ℕ} (D : Set (Ambient n)) (t : Time)
    (f g : Ambient n → ℝ≥0∞) (w : Path (Ambient n)) : ℝ≥0∞ :=
  if (t : ℝ≥0∞) < exitTime D w then f (w 0) * g (w t) else 0

private theorem measurable_killedEndpointWeight {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (t : Time) {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (killedEndpointWeight D t f g) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_exitTime hD))
    ((hf.comp (ContinuousMap.measurable_eval 0)).mul
      (hg.comp (ContinuousMap.measurable_eval t))) measurable_const

/-- A law whose reversed past agrees with its stopped past gives a symmetric
killed endpoint law after averaging translations against Lebesgue measure. -/
private theorem lintegral_killedEndpointWeight_swap_of_map_reversal {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (t : Time) {μ : Measure (Path (Ambient n))} [SFinite μ]
    {R S : Path (Ambient n) → Path (Ambient n)} (hR : Measurable R) (hS : Measurable S)
    (hRev : μ.map R = μ.map S)
    (hREval : ∀ w s, R w s = w (t - min s t) - w t)
    (hSEval : ∀ w s, s ≤ t → S w s = w s)
    (hStart : ∀ᵐ w ∂μ, w 0 = 0)
    {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ w, killedEndpointWeight D t f g w ∂μ.map (translatePath x) ∂volume) =
      ∫⁻ x, ∫⁻ w, killedEndpointWeight D t g f w ∂μ.map (translatePath x) ∂volume := by
  let F (x : Ambient n) (w : Path (Ambient n)) := killedEndpointWeight D t f g (translatePath x w)
  let G (x : Ambient n) (w : Path (Ambient n)) := killedEndpointWeight D t g f (translatePath x w)
  have hF : Measurable (uncurry F) :=
    (measurable_killedEndpointWeight hD t hf hg).comp measurable_translatePath
  have hG : Measurable (uncurry G) :=
    (measurable_killedEndpointWeight hD t hg hf).comp measurable_translatePath
  have hTranslate (x : Ambient n) : Measurable (translatePath x) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  simp_rw [lintegral_map (measurable_killedEndpointWeight hD t hf hg) (hTranslate _),
    lintegral_map (measurable_killedEndpointWeight hD t hg hf) (hTranslate _)]
  change (∫⁻ x, ∫⁻ w, F x w ∂μ ∂volume) = ∫⁻ x, ∫⁻ w, G x w ∂μ ∂volume
  calc
    _ = ∫⁻ w, ∫⁻ x, F x w ∂volume ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ w, ∫⁻ x, G x (R w) ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hStart] with w hw
      calc
        _ = ∫⁻ x, G (x + w t) (R w) ∂volume := by
          apply lintegral_congr
          intro x
          have hsurv := past_survives_reversed_iff hD t x w (R w) (hREval w)
          have h0 : R w 0 = 0 := by simp [hREval]
          have ht : R w t = -w t := by simp [hREval, hw]
          simp only [F, G, killedEndpointWeight, ← hsurv, translatePath_apply, hw, h0, ht,
            add_zero, add_neg_cancel_right, mul_comm]
        _ = _ := lintegral_add_right_eq_self (fun x ↦ G x (R w)) (w t)
    _ = ∫⁻ w, (∫⁻ x, G x w ∂volume) ∂μ.map R :=
      (lintegral_map (hG.lintegral_prod_left (μ := volume)) hR).symm
    _ = ∫⁻ w, ∫⁻ x, G x (S w) ∂volume ∂μ := by
      rw [hRev, lintegral_map (hG.lintegral_prod_left (μ := volume)) hS]
    _ = ∫⁻ w, ∫⁻ x, G x w ∂volume ∂μ := by
      apply lintegral_congr
      intro w
      apply lintegral_congr
      intro x
      have hsame : (t : ℝ≥0∞) < exitTime D (translatePath x (S w)) ↔
          (t : ℝ≥0∞) < exitTime D (translatePath x w) := by
        simp only [lt_exitTime_iff_forall hD, translatePath_apply]
        constructor <;> intro h s hs <;> simpa only [hSEval w s hs] using h s hs
      simp only [G, killedEndpointWeight, hsame, translatePath_apply,
        hSEval w 0 zero_le, hSEval w t le_rfl]
    _ = _ := (lintegral_lintegral_swap hG.aemeasurable).symm


/-- The killed transition operator is symmetric against Lebesgue measure. -/
theorem lintegral_killedTransition_swap {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (t : Time) {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * killedTransition D t g x) =
      ∫⁻ x, g x * killedTransition D t f x := by
  have hWeight (x : Ambient n) (a b : Ambient n → ℝ≥0∞) (hb : Measurable b) :
      (∫⁻ w, killedEndpointWeight D t a b w ∂euclideanWiener n x) =
        a x * killedTransition D t b x := by
    have hB : Measurable (killedPayoff D b t) :=
      (measurable_killedPayoff hD hb).comp (measurable_const.prodMk measurable_id)
    rw [killedTransition, ← lintegral_const_mul _ hB]
    apply lintegral_congr_ae
    filter_upwards [euclideanWiener_ae_start x] with w hw
    simp only [killedEndpointWeight, killedPayoff, hw, mul_ite, mul_zero]
  have h := lintegral_killedEndpointWeight_swap_of_map_reversal hD t
    (measurable_reversedPast t) (measurable_stoppedPast_borel t)
    (map_reversedPast_euclideanWiener n t) (fun _ _ ↦ rfl)
    (fun w s hs ↦ by simp [min_eq_left hs]) (euclideanWiener_ae_start (0 : Ambient n)) hf hg
  simp_rw [map_translatePath_euclideanWiener, hWeight _ f g hg, hWeight _ g f hf] at h
  exact h

/-- The expected occupation of the path before exit, integrated against Lebesgue time. -/
def killedOccupation {n : ℕ} (D : Set (Ambient n)) (g : Ambient n → ℝ≥0∞)
    (x : Ambient n) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ r in Ici (0 : ℝ), killedPayoff D g r.toNNReal w) ∂euclideanWiener n x

theorem killedOccupation_eq_lintegral_transition {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ≥0∞} (hg : Measurable g) (x : Ambient n) :
    killedOccupation D g x = ∫⁻ r in Ici (0 : ℝ), killedTransition D r.toNNReal g x := by
  have hF : Measurable (fun q : ℝ × Path (Ambient n) ↦ killedPayoff D g q.1.toNNReal q.2) :=
    (measurable_killedPayoff hD hg).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  exact (lintegral_lintegral_swap hF.aemeasurable).symm

private theorem lintegral_killedOccupation_eq_transition {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) {f g : Ambient n → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * killedOccupation D g x) =
      ∫⁻ r in Ici (0 : ℝ), (∫⁻ x, f x * killedTransition D r.toNNReal g x) := by
  have hP : Measurable (fun q : ℝ × Ambient n ↦ killedTransition D q.1.toNNReal g q.2) :=
    (measurable_killedTransition hD hg).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  simp_rw [killedOccupation_eq_lintegral_transition hD hg]
  calc
    (∫⁻ x, f x * (∫⁻ r in Ici (0 : ℝ), killedTransition D r.toNNReal g x)) =
        ∫⁻ x, (∫⁻ r in Ici (0 : ℝ), f x * killedTransition D r.toNNReal g x) := by
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul (f x) (hP.comp (measurable_id.prodMk measurable_const))).symm
    _ = _ := lintegral_lintegral_swap
      (((hf.comp measurable_fst).mul (hP.comp measurable_swap)).aemeasurable)

/-- The killed occupation operator is symmetric on nonnegative measurable functions. -/
theorem lintegral_killedOccupation_swap {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * killedOccupation D g x) = ∫⁻ x, g x * killedOccupation D f x := by
  rw [lintegral_killedOccupation_eq_transition hD hf hg,
    lintegral_killedOccupation_eq_transition hD hg hf]
  exact lintegral_congr fun r ↦ lintegral_killedTransition_swap hD r.toNNReal hf hg


end

end Harmonic
