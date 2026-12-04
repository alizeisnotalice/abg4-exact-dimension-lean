module

public import Harmonic.DynkinStopping
public import Harmonic.KilledReversibility
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Dynkin's formula at finite first exits

The bounded-exit identity passes to an almost surely finite exit under a
uniform bound on the stopped test and finite absolute killed occupation.
For a nonnegative, bounded generator, the bounded-exit identities themselves
bound the full killed occupation by monotone convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

private def exitPathTime (pole : Ambient n) : Measure (Path (Ambient n) × ℝ) :=
  (euclideanWiener n pole).prod (volume.restrict (Ioi 0))

private def exitRealIntegrand (D : Set (Ambient n)) (g : Ambient n → ℝ)
    (q : Path (Ambient n) × ℝ) : ℝ :=
  if (q.2.toNNReal : ℝ≥0∞) < exitTime D q.1 then g (q.1 q.2.toNNReal) else 0

private theorem measurable_exitRealIntegrand {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Measurable g) : Measurable (exitRealIntegrand D g) := by
  unfold exitRealIntegrand
  exact Measurable.ite
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_snd.real_toNNReal)
      ((measurable_exitTime hD).comp measurable_fst))
    (hg.comp (continuous_eval.measurable.comp (measurable_fst.prodMk
      measurable_snd.real_toNNReal))) measurable_const

private def exitTimeCut (T : Time) : Set (Path (Ambient n) × ℝ) :=
  Prod.snd ⁻¹' Iio (T : ℝ)

private theorem measurableSet_exitTimeCut (T : Time) :
    MeasurableSet (exitTimeCut (n := n) T) := measurable_snd measurableSet_Iio

private def exitRealCut (D : Set (Ambient n)) (g : Ambient n → ℝ) (T : Time) :=
  (exitTimeCut T).indicator (exitRealIntegrand D g)

private theorem measurable_exitRealCut {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Measurable g) (T : Time) : Measurable (exitRealCut D g T) :=
  (measurable_exitRealIntegrand hD hg).indicator (measurableSet_exitTimeCut T)

private theorem integral_exitRealCut_path (D : Set (Ambient n)) (g : Ambient n → ℝ)
    (T : Time) (w : Path (Ambient n)) :
    (∫ r in Ioi (0 : ℝ), exitRealCut D g T (w, r)) =
      ∫ r in (0 : ℝ)..(boundedExitTime D T w : ℝ), g (w r.toNNReal) := by
  let σ : ℝ := boundedExitTime D T w
  have hr (r : ℝ) (hpos : r ∈ Ioi (0 : ℝ)) :
      exitRealCut D g T (w, r) = (Iio σ).indicator (fun s : ℝ ↦ g (w s.toNNReal)) r := by
    have hcast (s : Time) : r.toNNReal < s ↔ r < (s : ℝ) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hpos.le]
    have hlt : r < σ ↔ (r.toNNReal : ℝ≥0∞) < exitTime D w ∧ r < (T : ℝ) := by
      rw [← hcast, ← ENNReal.coe_lt_coe, coe_boundedExitTime, lt_min_iff,
        ENNReal.coe_lt_coe, hcast]
    by_cases hσ : r < σ
    · obtain ⟨hExit, hT⟩ := hlt.mp hσ
      simp [exitRealCut, exitTimeCut, exitRealIntegrand, hExit, hT, hσ]
    · by_cases hT : r < (T : ℝ)
      · have hExit : ¬ (r.toNNReal : ℝ≥0∞) < exitTime D w :=
          fun hExit ↦ hσ (hlt.mpr ⟨hExit, hT⟩)
        simp [exitRealCut, exitTimeCut, exitRealIntegrand, hExit, hT, hσ]
      · simp [exitRealCut, exitTimeCut, hT, hσ]
  rw [setIntegral_congr_fun measurableSet_Ioi hr, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
    intervalIntegral.integral_of_le (boundedExitTime D T w).coe_nonneg,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private theorem integral_exitRealCut {D : Set (Ambient n)} {g : Ambient n → ℝ}
    {pole : Ambient n} {T : Time} (h : Integrable (exitRealCut D g T) (exitPathTime pole)) :
    (∫ q, exitRealCut D g T q ∂exitPathTime pole) =
      ∫ w, (∫ r in (0 : ℝ)..(boundedExitTime D T w : ℝ), g (w r.toNNReal))
        ∂euclideanWiener n pole := by
  rw [exitPathTime, integral_prod _ h]
  exact integral_congr_ae (Eventually.of_forall (integral_exitRealCut_path D g T))

private theorem killedOccupation_eq_prod_exitRealIntegrand {D : Set (Ambient n)}
    (hD : IsOpen D) {g : Ambient n → ℝ} (hg : Measurable g) (pole : Ambient n)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hφ₀ : φ 0 = 0) :
    killedOccupation D (fun x ↦ φ (g x)) pole =
      ∫⁻ q, φ (exitRealIntegrand D g q) ∂exitPathTime pole := by
  have hm : Measurable (fun q ↦ φ (exitRealIntegrand D g q)) :=
    hφ.comp (measurable_exitRealIntegrand hD hg)
  rw [exitPathTime, lintegral_prod _ hm.aemeasurable, killedOccupation]
  apply lintegral_congr
  intro w
  rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)) (μ := volume))]
  apply lintegral_congr
  intro r
  by_cases hp : (r.toNNReal : ℝ≥0∞) < exitTime D w <;>
    simp [killedPayoff, exitRealIntegrand, hp, hφ₀]

private theorem eventually_nat_lt_cutoff (r : ℝ) : ∀ᶠ m : ℕ in atTop, r < (m : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_gt r
  exact eventually_atTop.2 ⟨a, fun b hb ↦ ha.trans_le (by exact_mod_cast hb)⟩

private theorem eventually_boundedExit_eq_exit (D : Set (Ambient n)) (w : Path (Ambient n))
    (hfinite : exitTime D w ≠ ⊤) :
    ∀ᶠ m : ℕ in atTop, boundedExitTime D (m : Time) w = (exitTime D w).toNNReal := by
  filter_upwards [eventually_nat_lt_cutoff ((exitTime D w).toNNReal : ℝ)] with m hm
  have hLt : (exitTime D w).toNNReal < (m : Time) := by exact_mod_cast hm
  have hle : exitTime D w ≤ (m : ℝ≥0∞) := by
    simpa only [ENNReal.coe_toNNReal hfinite, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hLt.le
  exact congrArg ENNReal.toNNReal (min_eq_left (by simpa using hle))

private theorem tendsto_integral_boundedExit_test (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) {f : Ambient n → ℝ} (hf : Measurable f)
    (hfinite : ∀ᵐ w ∂euclideanWiener n pole, exitTime D w ≠ ⊤) {F : ℝ}
    (hF : ∀ᵐ w ∂euclideanWiener n pole, ∀ T : Time, |f (w (boundedExitTime D T w))| ≤ F) :
    Tendsto (fun m : ℕ ↦ ∫ w, f (w (boundedExitTime D (m : Time) w)) ∂euclideanWiener n pole)
      atTop (𝓝 (∫ y, f y ∂harmonicMeasure D pole)) := by
  have hfull : {w | exitTime D w ≠ ⊤} =ᵐ[euclideanWiener n pole] univ := by
    filter_upwards [hfinite] with w hw
    simp [hw]
  rw [harmonicMeasure, firstExitLaw, Measure.restrict_congr_set hfull, Measure.restrict_univ,
    integral_map (measurable_exitPoint hD).aemeasurable hf.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ F) (fun m ↦ ?_)
    (integrable_const _) (fun m ↦ hF.mono fun w hw ↦ ?_) (hfinite.mono fun w hw ↦ ?_)
  · exact (hf.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_boundedExitTime hD (m : Time))))).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hw (m : Time)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_boundedExit_eq_exit D w hw] with m hm
    simp [exitPoint, hm]

private theorem integrable_exitRealIntegrand {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Measurable g) {pole : Ambient n}
    (hOccupation : killedOccupation D (fun x ↦ ENNReal.ofReal |g x|) pole ≠ ⊤) :
    Integrable (exitRealIntegrand D g) (exitPathTime pole) := by
  refine ⟨(measurable_exitRealIntegrand hD hg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [killedOccupation_eq_prod_exitRealIntegrand hD hg pole
    (fun r ↦ ENNReal.ofReal |r|) continuous_abs.measurable.ennreal_ofReal (by simp)] at hOccupation
  simpa only [Real.norm_eq_abs, lt_top_iff_ne_top]
    using hOccupation

private theorem integral_exitRealIntegrand_eq_killedOccupation_sub {D : Set (Ambient n)}
    (hD : IsOpen D) {g : Ambient n → ℝ} (hg : Measurable g) {pole : Ambient n}
    (hInt : Integrable (exitRealIntegrand D g) (exitPathTime pole)) :
    (∫ q, exitRealIntegrand D g q ∂exitPathTime pole) =
      (killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole).toReal -
        (killedOccupation D (fun x ↦ ENNReal.ofReal (-g x)) pole).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt,
    killedOccupation_eq_prod_exitRealIntegrand hD hg pole ENNReal.ofReal ENNReal.measurable_ofReal
      (by simp),
    killedOccupation_eq_prod_exitRealIntegrand hD hg pole (fun r ↦ ENNReal.ofReal (-r))
      continuous_neg.measurable.ennreal_ofReal (by simp)]

private theorem tendsto_integral_exitRealCut {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Measurable g) {pole : Ambient n}
    (hInt : Integrable (exitRealIntegrand D g) (exitPathTime pole)) :
    Tendsto (fun m : ℕ ↦ ∫ w, (∫ r in (0 : ℝ)..(boundedExitTime D (m : Time) w : ℝ),
      g (w r.toNNReal)) ∂euclideanWiener n pole) atTop
      (𝓝 (∫ q, exitRealIntegrand D g q ∂exitPathTime pole)) := by
  have hCutInt (m : ℕ) := hInt.indicator (measurableSet_exitTimeCut (m : Time))
  simp_rw [← integral_exitRealCut (hCutInt _)]
  refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖exitRealIntegrand D g q‖)
    (fun m ↦ (measurable_exitRealCut hD hg (m : Time)).aestronglyMeasurable) hInt.norm
    (fun m ↦ Eventually.of_forall fun q ↦ ?_) (Eventually.of_forall fun q ↦ ?_)
  · by_cases hq : q ∈ exitTimeCut (m : Time) <;> simp [exitRealCut, hq]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nat_lt_cutoff q.2] with m hm
    have hq : q ∈ exitTimeCut (m : Time) := by simpa [exitTimeCut] using hm
    simp [exitRealCut, hq]

/-- The bounded-exit identities imply the full Dynkin identity when the killed occupation
of the absolute generator is finite. -/
theorem dynkin_exit_of_boundedExit (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D)
    {f g : Ambient n → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfinite : ∀ᵐ w ∂euclideanWiener n pole, exitTime D w ≠ ⊤) {F : ℝ}
    (hF : ∀ᵐ w ∂euclideanWiener n pole, ∀ T : Time, |f (w (boundedExitTime D T w))| ≤ F)
    (hDynkin : ∀ T : Time,
      (∫ w, f (w (boundedExitTime D T w)) ∂euclideanWiener n pole) - f pole =
        ∫ w, (∫ r in (0 : ℝ)..(boundedExitTime D T w : ℝ), g (w r.toNNReal))
          ∂euclideanWiener n pole)
    (hOccupation : killedOccupation D (fun x ↦ ENNReal.ofReal |g x|) pole ≠ ⊤) :
    (∫ y, f y ∂harmonicMeasure D pole) - f pole =
      (killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole).toReal -
        (killedOccupation D (fun x ↦ ENNReal.ofReal (-g x)) pole).toReal := by
  have hInt := integrable_exitRealIntegrand hD hg hOccupation
  have hLeft := (tendsto_integral_boundedExit_test pole hD hf hfinite hF).sub_const (f pole)
  have hRight := (tendsto_integral_exitRealCut hD hg hInt).congr
    fun m : ℕ ↦ (hDynkin (m : Time)).symm
  exact (tendsto_nhds_unique hLeft hRight).trans
    (integral_exitRealIntegrand_eq_killedOccupation_sub hD hg hInt)

private theorem abs_exitRealIntegrand_le {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} {G : ℝ} (hG : ∀ y ∈ D, |g y| ≤ G)
    (q : Path (Ambient n) × ℝ) : |exitRealIntegrand D g q| ≤ max G 0 := by
  unfold exitRealIntegrand
  split_ifs with hq
  · exact (hG _ ((lt_exitTime_iff_forall hD _ _).mp hq _ le_rfl)).trans (le_max_left _ _)
  · simp

private theorem exitRealIntegrand_nonneg {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg₀ : ∀ y ∈ D, 0 ≤ g y) (q : Path (Ambient n) × ℝ) :
    0 ≤ exitRealIntegrand D g q := by
  unfold exitRealIntegrand
  split_ifs with hq
  · exact hg₀ _ ((lt_exitTime_iff_forall hD _ _).mp hq _ le_rfl)
  · exact le_rfl

private theorem integrable_exitRealCut_of_bound {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Measurable g) {G : ℝ} (hG : ∀ y ∈ D, |g y| ≤ G)
    (pole : Ambient n) (T : Time) : Integrable (exitRealCut D g T) (exitPathTime pole) := by
  have hMass : exitPathTime pole (exitTimeCut (n := n) T) ≠ ⊤ := by
    rw [exitPathTime, exitTimeCut, ← univ_prod, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply measurableSet_Iio, inter_comm, Ioi_inter_Iio, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  apply (integrable_indicator_iff (measurableSet_exitTimeCut T)).2
  exact (integrableOn_const (C := max G 0) hMass).mono'
    (measurable_exitRealIntegrand hD hg).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using abs_exitRealIntegrand_le hD hG q)

/-- For a generator nonnegative and bounded on the domain, the bounded-exit Dynkin
identities already bound the full occupation. -/
theorem dynkin_exit_of_boundedExit_nonneg (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D)
    {f g : Ambient n → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfinite : ∀ᵐ w ∂euclideanWiener n pole, exitTime D w ≠ ⊤) {F G : ℝ}
    (hF : ∀ᵐ w ∂euclideanWiener n pole, ∀ T : Time, |f (w (boundedExitTime D T w))| ≤ F)
    (hg₀ : ∀ y ∈ D, 0 ≤ g y) (hG : ∀ y ∈ D, |g y| ≤ G)
    (hDynkin : ∀ T : Time,
      (∫ w, f (w (boundedExitTime D T w)) ∂euclideanWiener n pole) - f pole =
        ∫ w, (∫ r in (0 : ℝ)..(boundedExitTime D T w : ℝ), g (w r.toNNReal))
          ∂euclideanWiener n pole) :
    killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole ≠ ⊤ ∧
      (∫ y, f y ∂harmonicMeasure D pole) - f pole =
        (killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole).toReal := by
  let C (m : ℕ) (q : Path (Ambient n) × ℝ) := ENNReal.ofReal (exitRealCut D g (m : Time) q)
  have hCutMeas (m : ℕ) : Measurable (C m) :=
    (measurable_exitRealCut hD hg (m : Time)).ennreal_ofReal
  have hCutMono : Monotone C := by
    intro a b hab q
    have hsub : exitTimeCut (n := n) (a : Time) ⊆ exitTimeCut (n := n) (b : Time) := by
      apply preimage_mono
      exact Iio_subset_Iio (by exact_mod_cast hab)
    by_cases hq : q ∈ exitTimeCut (a : Time)
    · simp [C, exitRealCut, hq, hsub hq]
    · simp [C, exitRealCut, hq]
  have hSup (q : Path (Ambient n) × ℝ) : (⨆ m, C m q) = ENNReal.ofReal (exitRealIntegrand D g q) := by
    obtain ⟨m, hm⟩ := exists_nat_gt q.2
    have hq : q ∈ exitTimeCut (m : Time) := by simpa [exitTimeCut] using hm
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · by_cases hq' : q ∈ exitTimeCut (m : Time) <;> simp [C, exitRealCut, hq']
    · simpa [C, exitRealCut, hq] using (le_iSup (fun m ↦ C m q) m)
  have hCutInt (m : ℕ) := integrable_exitRealCut_of_bound hD hg hG pole (m : Time)
  have hCutBound (m : ℕ) : (∫⁻ q, C m q ∂exitPathTime pole) ≤ ENNReal.ofReal (F - f pole) := by
    have hCut₀ : 0 ≤ᵐ[exitPathTime pole] exitRealCut D g (m : Time) := by
      exact Eventually.of_forall fun q ↦ indicator_nonneg (fun _ _ ↦ exitRealIntegrand_nonneg hD hg₀ _) _
    have hBound : (∫ w, f (w (boundedExitTime D (m : Time) w)) ∂euclideanWiener n pole) ≤ F :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs, measureReal_def] using
          (norm_integral_le_of_norm_le_const (μ := euclideanWiener n pole) (C := F)
            (f := fun w ↦ f (w (boundedExitTime D (m : Time) w)))
            (hF.mono fun w hw ↦ by simpa only [Real.norm_eq_abs] using hw (m : Time))))
    rw [show (∫⁻ q, C m q ∂exitPathTime pole) = _ from
      (ofReal_integral_eq_lintegral_ofReal (hCutInt m) hCut₀).symm,
      integral_exitRealCut (hCutInt m), ← hDynkin]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hBound _)
  have hOcc := killedOccupation_eq_prod_exitRealIntegrand hD hg pole
    ENNReal.ofReal ENNReal.measurable_ofReal (by simp)
  have hFin : killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole ≠ ⊤ := by
    rw [hOcc]
    simp_rw [← hSup]
    rw [lintegral_iSup hCutMeas hCutMono]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le hCutBound)
  have hAbs : killedOccupation D (fun x ↦ ENNReal.ofReal |g x|) pole =
      killedOccupation D (fun x ↦ ENNReal.ofReal (g x)) pole := by
    rw [killedOccupation_eq_prod_exitRealIntegrand hD hg pole (fun r ↦ ENNReal.ofReal |r|)
      continuous_abs.measurable.ennreal_ofReal (by simp), hOcc]
    exact lintegral_congr fun q ↦ by rw [abs_of_nonneg (exitRealIntegrand_nonneg hD hg₀ q)]
  have hNeg : killedOccupation D (fun x ↦ ENNReal.ofReal (-g x)) pole = 0 := by
    rw [killedOccupation_eq_prod_exitRealIntegrand hD hg pole (fun r ↦ ENNReal.ofReal (-r))
      continuous_neg.measurable.ennreal_ofReal (by simp)]
    have h (q : Path (Ambient n) × ℝ) : ENNReal.ofReal (-exitRealIntegrand D g q) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (exitRealIntegrand_nonneg hD hg₀ q))
    simp [h]
  refine ⟨hFin, ?_⟩
  have h := dynkin_exit_of_boundedExit pole hD hf hg hfinite hF hDynkin (hAbs ▸ hFin)
  simpa [hNeg] using h

end

end Harmonic
