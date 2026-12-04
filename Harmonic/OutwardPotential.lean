module

public import Harmonic.ExitPotential
public import Harmonic.PlanarFlux
public import Harmonic.CorkscrewEscape

/-!
# Positivity and boundary regularity of the planar flux potential
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

noncomputable section

variable {n : ℕ} {D : Set (Ambient (n + 1))} {H : ℝ}

/-- The flux potential is the actual height minus the Brownian extension of
the height function. -/
theorem planarFluxPotential_eq_exitPotential (p : Ambient (n + 1)) :
    planarFluxPotential D p = planarHeight p - exitPotential D planarHeight p := rfl

theorem harmonicOnNhd_planarFluxPotential (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x) :
    InnerProductSpace.HarmonicOnNhd (planarFluxPotential D) D :=
  harmonicOnNhd_outward_height_potential hD (fun _ hx => hUpper hx) hLower

theorem planarFluxPotential_eq_zero_of_notMem (hD : IsOpen D) {p : Ambient (n + 1)}
    (hp : p ∉ D) : planarFluxPotential D p = 0 := by
  rw [planarFluxPotential, meanExitHeight_eq_of_notMem hD hp, sub_self]

/-- The true planar flux potential is nonnegative at every pole, including
the part of the domain below the entrance plane. -/
theorem planarFluxPotential_nonneg (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (p : Ambient (n + 1)) : 0 ≤ planarFluxPotential D p := by
  by_cases hp : 0 < planarHeight p
  · exact hp.le.trans
      (outward_height_potential_bounds hD (fun _ hx => hUpper hx) hLower (hUpper hp)).1
  · have h := (entrance_density_occupation hD hUpper hLower).2 p
    rw [entrancePotential_of_nonpos (le_of_not_gt hp)] at h
    unfold planarFluxPotential
    linarith [ENNReal.toReal_nonneg
      (a := killedOccupation D (fun y => ENNReal.ofReal (entranceDensity (planarHeight y))) p)]

private theorem abs_sub_planarHeight_le_dist (x y : Ambient (n + 1)) :
    |planarHeight x - planarHeight y| ≤ dist x y := by
  simpa only [Real.dist_eq, planarHeight] using PiLp.dist_apply_le x y (Fin.last n)

private theorem planarHeight_frontier_bounds (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {x : Ambient (n + 1)} (hx : x ∈ frontier D) :
    -H ≤ planarHeight x ∧ planarHeight x ≤ 0 := by
  have hx' := hx
  rw [frontier, hD.interior_eq] at hx'
  exact ⟨closure_minimal (fun x hx => hLower x hx)
      (isClosed_Ici.preimage continuous_planarHeight) hx'.1,
    le_of_not_gt (fun h => hx'.2 (hUpper h))⟩

/-- The error in the expected exit height is bounded by a localization
radius plus the total slab depth times the probability of an exit beyond
that radius. -/
theorem abs_meanExitHeight_sub_le_of_exit_displacement (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {x p : Ambient (n + 1)} (hx : x ∈ frontier D) (hp : p ∈ D)
    {r : ℝ} (hr : 0 ≤ r) :
    |meanExitHeight D p - planarHeight x| ≤ r +
      H * (harmonicMeasure D p).real (closedBall x r)ᶜ := by
  let μ := harmonicMeasure D p
  let h := planarHeight (n := n)
  let A := (closedBall x r)ᶜ
  let P := A.indicator (fun _ : Ambient (n + 1) => (1 : ℝ))
  let : IsProbabilityMeasure μ :=
    firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit p hLower)
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet.compl
  have hP : Integrable P μ := (integrable_const (1 : ℝ)).indicator hA
  have hI : Integrable (fun y => h y - h x) μ :=
    (integrable_planarHeight_harmonicMeasure hD hUpper hLower p).sub (integrable_const _)
  have hAE : ∀ᵐ y ∂μ, |h y - h x| ≤ r + H * P y := by
    filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower p] with y hy
    by_cases hyA : y ∈ A
    · rw [show P y = 1 from indicator_of_mem hyA _, mul_one]
      have hy' : -H ≤ h y := by simpa only [min_eq_left (hLower p hp)] using hy.1
      have hx' := planarHeight_frontier_bounds hD hUpper hLower hx
      exact (abs_le.mpr ⟨by linarith [hx'.2], by linarith [hy.2, hx'.1]⟩ :
        |h y - h x| ≤ H).trans (by linarith)
    · rw [show P y = 0 from indicator_of_notMem hyA _, mul_zero, add_zero]
      exact (abs_sub_planarHeight_le_dist y x).trans (mem_closedBall.mp (by simpa [A] using hyA))
  calc
    |meanExitHeight D p - planarHeight x| = |∫ y, h y - h x ∂μ| := by
      rw [integral_sub (integrable_planarHeight_harmonicMeasure hD hUpper hLower p)
        (integrable_const _), integral_const, probReal_univ, one_smul]
      rfl
    _ ≤ ∫ y, |h y - h x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => h y - h x)
    _ ≤ ∫ y, r + H * P y ∂μ :=
      integral_mono_ae hI.abs ((integrable_const r).add (hP.const_mul H)) hAE
    _ = _ := by
      rw [integral_add (integrable_const r) (hP.const_mul H), integral_const,
        probReal_univ, one_smul, integral_const_mul]
      unfold P
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

/-- An exterior ball at every sufficiently small scale at a given boundary
point forces the planar flux potential to vanish continuously there. -/
theorem continuousAt_planarFluxPotential_of_exteriorBalls (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {x : Ambient (n + 1)} (hx : x ∈ frontier D)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hHole : ∀ s, 0 < s → s ≤ R → ∃ z : Ambient (n + 1),
      dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ) :
    ContinuousAt (planarFluxPotential D) x := by
  have hxD : x ∉ D := by
    rw [frontier, hD.interior_eq] at hx
    exact hx.2
  have hx0 := planarFluxPotential_eq_zero_of_notMem hD hxD
  have hH : 0 ≤ H := by
    have h := planarHeight_frontier_bounds hD hUpper hLower hx
    linarith [h.1, h.2]
  obtain ⟨L, hL, q, hq0, hq1, hExit⟩ := exteriorBall_exit_displacement_of_ae_finite
    (n := n + 1) (by omega) ha
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hqTop : q ≠ ⊤ := (hq1.trans_le le_top).ne
  have hqt : Tendsto (fun k : ℕ => H * (q ^ k).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_apply] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)).const_mul H
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := (hqt.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  let s := min R (ε / 4)
  have hs0 : 0 < s := lt_min hR (by positivity)
  have hsR : s ≤ R := min_le_left _ _
  have hse : s ≤ ε / 4 := min_le_right _ _
  let r := s / L ^ k
  have hr : 0 < r := div_pos hs0 (pow_pos hL0 _)
  have hrk : r * L ^ k = s := div_mul_cancel₀ _ (pow_ne_zero _ hL0.ne')
  have hrs : r ≤ s := div_le_self hs0.le (one_le_pow₀ hL.le)
  refine ⟨r, hr, fun p hp => ?_⟩
  rw [Real.dist_eq, hx0, sub_zero]
  by_cases hpD : p ∈ D
  · have hm := hExit hD (fun y => planar_ae_finiteExit y hLower)
      (x := x) (p := p) hr ⟨hpD, hp⟩ k (fun j hj => hHole _ (mul_pos hr (pow_pos hL0 _))
        ((show r * L ^ j ≤ r * L ^ k from
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL.le hj.le) hr.le).trans
            (hrk.symm ▸ hsR)))
    rw [hrk] at hm
    have hm' : (harmonicMeasure D p).real (closedBall x s)ᶜ ≤ (q ^ k).toReal :=
      ENNReal.toReal_mono (ENNReal.pow_ne_top hqTop) hm
    have hEstimate := abs_meanExitHeight_sub_le_of_exit_displacement hD hUpper hLower hx hpD hs0.le
    calc
      |planarFluxPotential D p| =
          |(planarHeight p - planarHeight x) - (meanExitHeight D p - planarHeight x)| := by
        unfold planarFluxPotential
        congr 1
        ring
      _ ≤ |planarHeight p - planarHeight x| + |meanExitHeight D p - planarHeight x| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (planarHeight p - planarHeight x) (-(meanExitHeight D p - planarHeight x)))
      _ ≤ dist p x + (s + H * (q ^ k).toReal) :=
        add_le_add (abs_sub_planarHeight_le_dist p x)
          (hEstimate.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' hH)))
      _ < ε := by linarith [show dist p x < r from hp]
  · simp [planarFluxPotential_eq_zero_of_notMem hD hpD, hε]

/-- Exterior balls pointwise at all boundary points give a continuous
extension by zero across the entire complement of the domain. -/
theorem continuous_planarFluxPotential_of_exteriorBalls (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hExterior : ∀ x ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient (n + 1), dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ) :
    Continuous (planarFluxPotential D) := by
  let U := planarFluxPotential D
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ D
  · exact (harmonicOnNhd_planarFluxPotential hD hUpper hLower x hx).1.continuousAt
  by_cases hx' : x ∈ frontier D
  · obtain ⟨a, R, ha, hR, hHole⟩ := hExterior x hx'
    exact continuousAt_planarFluxPotential_of_exteriorBalls hD hUpper hLower hx' ha hR hHole
  · have hxcl : x ∉ closure D := fun h => hx' ⟨h, fun hin => hx (interior_subset hin)⟩
    have hOpen : (closure D)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxcl
    have heq : U =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hOpen] with y hy
      exact planarFluxPotential_eq_zero_of_notMem hD (fun hy' => hy (subset_closure hy'))
    exact continuousAt_const.congr heq.symm

private theorem integral_planarHeight_ball (p : Ambient (n + 1)) (r : ℝ) :
    ∫ y in ball p r, planarHeight y =
      (volume : Measure (Ambient (n + 1))).real (ball p r) * planarHeight p := by
  let R (y : Ambient (n + 1)) := (p + p) + -y
  have hR : MeasurePreserving R volume volume :=
    (measurePreserving_add_left volume (p+p)).comp (Measure.measurePreserving_neg volume)
  have hBall (y : Ambient (n + 1)) : R y ∈ ball p r ↔ y ∈ ball p r := by
    have h : R y - p = -(y - p) := by unfold R; abel
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, h, norm_neg]
  have hHeight (y : Ambient (n + 1)) :
      planarHeight (R y) - planarHeight p = -(planarHeight y - planarHeight p) := by
    unfold R planarHeight
    simp
    ring
  let F := (ball p r).indicator (fun y => planarHeight y - planarHeight p)
  have hF : Measurable F :=
    (continuous_planarHeight.measurable.sub measurable_const).indicator isOpen_ball.measurableSet
  have hReflect (y : Ambient (n + 1)) : F (R y) = -F y := by
    by_cases hy : y ∈ ball p r
    · change (ball p r).indicator (fun z => planarHeight z - planarHeight p) (R y) =
        -(ball p r).indicator (fun z => planarHeight z - planarHeight p) y
      rw [indicator_of_mem ((hBall y).mpr hy), indicator_of_mem hy, hHeight y]
    · rw [show F (R y) = 0 from indicator_of_notMem (fun h => hy ((hBall y).mp h)) _,
        show F y = 0 from indicator_of_notMem hy _, neg_zero]
  have heq : (∫ y, F y) = -(∫ y, F y) := by
    calc
      _ = ∫ y, F y ∂((volume : Measure (Ambient (n + 1))).map R) := by rw [hR.map_eq]
      _ = ∫ y, F (R y) := integral_map hR.aemeasurable hF.aestronglyMeasurable
      _ = _ := by simp_rw [hReflect, integral_neg]
  have hi : IntegrableOn planarHeight (ball p r) volume :=
    (continuous_planarHeight.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hC : IntegrableOn (fun _ : Ambient (n + 1) => planarHeight p) (ball p r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hz : (∫ y, F y) = 0 := by linarith
  change (∫ y, (ball p r).indicator (fun y => planarHeight y - planarHeight p) y) = 0 at hz
  rw [integral_indicator isOpen_ball.measurableSet, integral_sub hi hC, setIntegral_const,
    smul_eq_mul] at hz
  linarith

/-- The planar flux potential itself satisfies the volume mean property on
all balls contained in the domain. -/
theorem planarFluxPotential_ball_mean (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (p : Ambient (n + 1)) {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ D) :
    ∫ y in ball p r, planarFluxPotential D y =
      (volume : Measure (Ambient (n + 1))).real (ball p r) * planarFluxPotential D p := by
  let f := (frontier D).indicator planarHeight
  have hf : Measurable f := continuous_planarHeight.measurable.indicator isClosed_frontier.measurableSet
  have hM (y : Ambient (n + 1)) : ‖f y‖ ≤ |H| := by
    by_cases hy : y ∈ frontier D
    · have hb := planarHeight_frontier_bounds hD hUpper hLower hy
      change ‖(frontier D).indicator planarHeight y‖ ≤ |H|
      rw [indicator_of_mem hy, Real.norm_eq_abs]
      exact abs_le.mpr ⟨(neg_le_neg (le_abs_self H)).trans hb.1, hb.2.trans (abs_nonneg H)⟩
    · change ‖(frontier D).indicator planarHeight y‖ ≤ |H|
      rw [indicator_of_notMem hy, norm_zero]
      exact abs_nonneg H
  have hex (y : Ambient (n + 1)) (hy : y ∈ D) : exitPotential D f y = meanExitHeight D y := by
    have hAE : ∀ᵐ z ∂harmonicMeasure D y, z ∈ frontier D :=
      mem_ae_iff.mpr (harmonicMeasure_frontier_compl hD hy)
    exact integral_congr_ae (hAE.mono fun z hz => indicator_of_mem hz _)
  have hMean := exitPotential_ball_mean (Nat.succ_pos n) hD
    (fun y _ => planar_ae_finiteExit y hLower) hf hM p hr hBall
  have hloc : IntegrableOn (exitPotential D f) (ball p r) volume := by
    apply (integrableOn_const (C := |H|) measure_ball_lt_top.ne).mono'
      (measurable_exitPotential hD hf).aestronglyMeasurable
    exact Eventually.of_forall (norm_exitPotential_le hD (abs_nonneg H) hM)
  have hI : IntegrableOn planarHeight (ball p r) volume :=
    (continuous_planarHeight.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hEq : ∫ y in ball p r, planarFluxPotential D y =
      ∫ y in ball p r, planarHeight y - exitPotential D f y :=
    setIntegral_congr_fun isOpen_ball.measurableSet (fun y hy => by
      rw [hex y (hBall hy), planarFluxPotential])
  rw [hEq, integral_sub hI hloc, integral_planarHeight_ball, hMean,
    hex p (hBall (mem_ball_self hr)), planarFluxPotential, mul_sub]

private theorem planarFluxPotential_zero_on_ball_of_zero (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {p : Ambient (n + 1)} {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ D)
    (hp : planarFluxPotential D p = 0) :
    ∀ y ∈ ball p r, planarFluxPotential D y = 0 := by
  let U := planarFluxPotential D
  intro y hy
  by_contra hy'
  have hyPos : 0 < U y := lt_of_le_of_ne (planarFluxPotential_nonneg hD hUpper hLower y)
    (Ne.symm hy')
  have hc := (harmonicOnNhd_planarFluxPotential hD hUpper hLower y (hBall hy)).1.continuousAt
  have hN : {x | 0 < U x} ∈ 𝓝 y := hc.tendsto (Ioi_mem_nhds hyPos)
  have hB : ball p r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp (inter_mem hN hB)
  have hMass : 0 < (volume : Measure (Ambient (n + 1))) (Function.support U ∩ ball p r) :=
    (measure_ball_pos (μ := volume) y hs).trans_le (measure_mono fun x hx =>
      ⟨(show 0 < U x from (hsB hx).1).ne', (hsB hx).2⟩)
  have hi : IntegrableOn U (ball p r) volume :=
    ((locallyIntegrable_planarFluxPotential hD hUpper hLower).integrableOn_isCompact
      (isCompact_closedBall (x := p) (r := r))).mono_set ball_subset_closedBall
  have hpos : 0 < ∫ x in ball p r, U x :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall
      (planarFluxPotential_nonneg hD hUpper hLower)) hi).mpr hMass
  have hmean := planarFluxPotential_ball_mean hD hUpper hLower p hr hBall
  change 0 < ∫ x in ball p r, planarFluxPotential D x at hpos
  rw [hmean, hp, mul_zero] at hpos
  exact hpos.false

/-- The true planar flux potential is strictly positive at every interior
pole when the outward domain is connected. -/
theorem planarFluxPotential_pos (hD : IsOpen D) (hConnected : IsConnected D)
    (hUpper : upperHalfSpace n ⊆ D) (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    {p : Ambient (n + 1)} (hp : p ∈ D) : 0 < planarFluxPotential D p := by
  let U := planarFluxPotential D
  let Z : Set D := {q | U q.val = 0}
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hConnected
  have hClosed : IsClosed Z := isClosed_eq
    (harmonicOnNhd_planarFluxPotential hD hUpper hLower).continuousOn.domRestrict continuous_const
  have hOpen : IsOpen Z := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD q.val q.property
    have hN : ∀ᶠ y : D in 𝓝 q, y.val ∈ ball q.val r :=
      continuous_subtype_val.continuousAt.tendsto (ball_mem_nhds q.val hr)
    exact hN.mono fun y hy =>
      planarFluxPotential_zero_on_ball_of_zero hD hUpper hLower hr hrD hq y.val hy
  by_contra! hpos
  have hp0 : U p = 0 := le_antisymm hpos (planarFluxPotential_nonneg hD hUpper hLower p)
  have hZ : Z = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨⟨p, hp⟩, hp0⟩
  let x : Ambient (n + 1) := PiLp.single 2 (Fin.last n) (1 : ℝ)
  have hx : planarHeight x = 1 := by simp [x, planarHeight]
  have hxD : x ∈ D := hUpper (show 0 < planarHeight x by rw [hx]; exact zero_lt_one)
  have hxZ : (⟨x, hxD⟩ : D) ∈ Z := by rw [hZ]; exact mem_univ _
  have hx0 : U x = 0 := hxZ
  have hx1 : planarHeight x ≤ U x :=
    (outward_height_potential_bounds hD (fun _ hy => hUpper hy) hLower hxD).1
  rw [hx, hx0] at hx1
  exact one_pos.not_ge hx1

end

end Harmonic
