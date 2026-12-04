module

public import Harmonic.PlanarMass
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stability of first exit in moving open domains

Compact containment on the two sides of the limiting boundary controls the
exit clock. Brownian motion at an exterior-corkscrew boundary enters the
open complement immediately, as follows from the geometric exit tail.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology CompactlySupported

@[expose] public section

namespace Harmonic

noncomputable section

/-- A fixed exterior aperture, at arbitrarily small scales from every
boundary point. The upper scale may depend on the boundary point. -/
def HasExteriorCorkscrews {n : ℕ} (D : Set (Ambient n)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x ∈ frontier D, ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ z : Ambient n, dist z x ≤ r ∧ ball z (a * r) ⊆ Dᶜ

/-- Interior and strict exterior compact sets persist in the approximants. -/
def CompactSideConvergence {n : ℕ} (domains : ℕ → Set (Ambient n))
    (D : Set (Ambient n)) : Prop :=
  (∀ K, IsCompact K → K ⊆ interior D → ∀ᶠ j in atTop, K ⊆ domains j) ∧
  (∀ K, IsCompact K → K ⊆ (closure D)ᶜ → ∀ᶠ j in atTop, K ⊆ (closure (domains j))ᶜ)

private theorem exitTime_toNNReal_le_iff_exists {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) {w : Path (Ambient n)} (hFin : exitTime D w ≠ ⊤) (t : Time) :
    (exitTime D w).toNNReal ≤ t ↔ ∃ s ≤ t, w s ∉ D := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hFin, exitTime_le_iff_exists hD]

private theorem measure_stays_closure_and_moves_eq_zero {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} {x : Ambient n} (hx : x ∈ closure D)
    {a r₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (holes : ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ z : Ambient n, dist z x ≤ r ∧ ball z (a * r) ⊆ Dᶜ)
    (t : Time) {R : ℝ} (hR : 0 < R) :
    euclideanWiener n x {w | w 0 = x ∧ (∀ s ≤ t, w s ∈ closure D) ∧ R ≤ dist (w t) x}
      = 0 := by
  obtain ⟨L, hL, q, _, hqOne, hTail⟩ :=
    exteriorBall_exit_displacement hn (a := a / 2) (by positivity)
  let b := min (R / 2) (r₀ / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbR : b < R := (min_le_left _ _).trans_lt (by linarith)
  have hbr₀ : b < r₀ := (min_le_right _ _).trans_lt (by linarith)
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hBound (k : ℕ) :
      euclideanWiener n x {w | w 0 = x ∧ (∀ s ≤ t, w s ∈ closure D) ∧
        R ≤ dist (w t) x} ≤ q ^ k := by
    let r := b / L ^ k
    have hr : 0 < r := div_pos hb (pow_pos hLpos k)
    have hRadius : r * L ^ k = b := div_mul_cancel₀ _ (pow_ne_zero _ hLpos.ne')
    have hScale (j : Fin k) : r * L ^ (j : ℕ) < r₀ := by
      calc
        _ ≤ r * L ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hL.le j.isLt.le) hr.le
        _ = b := hRadius
        _ < r₀ := hbr₀
    choose z hz hHole using fun j : Fin k ↦
      holes (r * L ^ (j : ℕ)) (by positivity) (hScale j)
    let V := (⋃ j : Fin k, closedBall (z j) (a / 2 * (r * L ^ (j : ℕ))))ᶜ
    have hV : IsOpen V := (isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall).isOpen_compl
    have hDV : closure D ⊆ V := by
      intro y hy
      simp only [V, mem_compl_iff, mem_iUnion, not_exists]
      intro j hBall
      have hs : 0 < r * L ^ (j : ℕ) := by positivity
      have hyBall : y ∈ ball (z j) (a * (r * L ^ (j : ℕ))) :=
        closedBall_subset_ball (by nlinarith only [mul_pos ha hs]) hBall
      have hExt : ball (z j) (a * (r * L ^ (j : ℕ))) ⊆ (closure D)ᶜ := by
        rw [← interior_compl]
        exact interior_maximal (hHole j) isOpen_ball
      exact hExt hyBall hy
    let U := V ∩ ball x R
    have hU : IsOpen U := hV.inter isOpen_ball
    have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
    have hxU : x ∈ U := ⟨hDV hx, mem_ball_self hR⟩
    have hBalls (j : ℕ) (hj : j < k) :
        ∃ y : Ambient n, dist y x ≤ r * L ^ j ∧ ball y (a / 2 * (r * L ^ j)) ⊆ Uᶜ := by
      refine ⟨z ⟨j, hj⟩, hz ⟨j, hj⟩, ?_⟩
      intro y hy hyU
      exact hyU.1 (mem_iUnion.mpr ⟨⟨j, hj⟩, ball_subset_closedBall hy⟩)
    have hMass := hTail hU hUb hr ⟨hxU, mem_ball_self hr⟩ k hBalls
    rw [hRadius, harmonicMeasure_eq_firstExitLaw,
      firstExitLaw_eq_map_of_ae_finiteExit _ _ (euclideanWiener_ae_finiteExit hn x hUb),
      Measure.map_apply (measurable_exitPoint hU) isClosed_closedBall.measurableSet.compl] at hMass
    apply le_trans (measure_mono ?_) hMass
    intro w hw
    obtain ⟨hStart, hStay, hFar⟩ := hw
    have hle : exitTime U w ≤ (t : ℝ≥0∞) :=
      (exitTime_le_iff_exists hU w t).2 ⟨t, le_rfl, fun hu ↦
        (not_lt_of_ge hFar) (mem_ball.mp hu.2)⟩
    have hFin : exitTime U w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hTime : (exitTime U w).toNNReal ≤ t := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    have hHit := exitPoint_mem_frontier hU (hStart.symm ▸ hxU) hFin
    have hHitOutside : exitPoint U w ∉ U := by
      rw [frontier, hU.interior_eq] at hHit
      exact hHit.2
    have hHitV : exitPoint U w ∈ V := hDV (hStay _ hTime)
    have hHitFar : R ≤ dist (exitPoint U w) x :=
      le_of_not_gt fun hNear ↦ hHitOutside ⟨hHitV, mem_ball.mpr hNear⟩
    exact fun hNear ↦ (not_le_of_gt (hbR.trans_le hHitFar)) (mem_closedBall.mp hNear)
  have hPow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqOne
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hPow (Eventually.of_forall hBound)) bot_le

private theorem ae_wiener_ne_initial_at_positive_time {n : ℕ} (hn : 0 < n)
    (x : Ambient n) {t : Time} (ht : t ≠ 0) :
    ∀ᵐ w ∂euclideanWiener n x, w t ≠ x := by
  let i : Fin n := ⟨0, hn⟩
  let coordinate := fun w : Path (Ambient n) ↦ (w t).ofLp i
  let μ := gaussianReal (x.ofLp i) t
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal ht
  have hMeasure : euclideanWiener n x (coordinate ⁻¹' {x.ofLp i}) = 0 :=
    ((euclideanWiener_coordinate_hasLaw x t i).measure_eq (measurableSet_singleton _)).trans
      (measure_singleton _)
  exact ae_iff.mpr (measure_mono_null (by
    intro w hw
    push Not at hw
    change w t = x at hw
    simp [coordinate, hw]) hMeasure)

private def smallScale (j : ℕ) : Time := 1 / ((j : Time) + 1)

private theorem smallScale_pos (j : ℕ) : 0 < smallScale j := by
  unfold smallScale
  positivity

private theorem exists_smallScale_lt {r : ℝ} (hr : 0 < r) :
    ∃ j : ℕ, (smallScale j : ℝ) < r := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  exact ⟨j, by simpa [smallScale] using hj⟩

/-- Brownian paths started at a limit boundary with exterior corkscrews
enter the open exterior at arbitrarily small times. -/
theorem ae_wiener_enters_exterior {n : ℕ} (hn : 0 < n) {D : Set (Ambient n)}
    (hc : HasExteriorCorkscrews D) {x : Ambient n} (hx : x ∈ frontier D) :
    ∀ᵐ w ∂euclideanWiener n x, ∀ t : Time, 0 < t → ∃ s < t, w s ∈ (closure D)ᶜ := by
  obtain ⟨a, ha, hAp⟩ := hc
  obtain ⟨r₀, hr₀, hHoles⟩ := hAp x hx
  have hSmall (j : ℕ) :
      ∀ᵐ w ∂euclideanWiener n x, ∃ s ≤ smallScale j, w s ∈ (closure D)ᶜ := by
    have hNull (k : ℕ) : ∀ᵐ w ∂euclideanWiener n x,
        ¬ (w 0 = x ∧ (∀ s ≤ smallScale j, w s ∈ closure D) ∧
          (smallScale k : ℝ) ≤ dist (w (smallScale j)) x) :=
      ae_iff.mpr (by
        simpa only [not_not] using
          (measure_stays_closure_and_moves_eq_zero hn (frontier_subset_closure hx)
            ha hr₀ hHoles (smallScale j) (R := (smallScale k : ℝ))
            (by exact_mod_cast (smallScale_pos k))))
    filter_upwards [euclideanWiener_ae_start x,
      ae_wiener_ne_initial_at_positive_time hn x (smallScale_pos j).ne',
      ae_all_iff.mpr hNull] with w hStart hMoves hAvoid
    by_contra! hStay
    obtain ⟨k, hk⟩ := exists_smallScale_lt (dist_pos.mpr hMoves)
    exact hAvoid k ⟨hStart, fun s hs ↦ notMem_compl_iff.mp (hStay s hs), hk.le⟩
  filter_upwards [ae_all_iff.mpr hSmall] with w hw t ht
  obtain ⟨j, hj⟩ := exists_smallScale_lt (by exact_mod_cast ht)
  obtain ⟨s, hs, hOut⟩ := hw j
  exact ⟨s, hs.trans_lt (by exact_mod_cast hj), hOut⟩

private theorem exitPoint_notMem_of_finite {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    {w : Path (Ambient n)} (hFin : exitTime D w ≠ ⊤) : exitPoint D w ∉ D := by
  let τ := (exitTime D w).toNNReal
  obtain ⟨s, hs, hOut⟩ :=
    (exitTime_toNNReal_le_iff_exists hD hFin τ).mp (le_refl τ)
  have hτs : τ ≤ s := (exitTime_toNNReal_le_iff_exists hD hFin s).mpr ⟨s, le_rfl, hOut⟩
  simpa only [exitPoint, hs.antisymm hτs] using hOut

private def exteriorEntry {n : ℕ} (D : Set (Ambient n)) : Set (Path (Ambient n)) :=
  {w | ∀ j : ℕ, ∃ s ≤ smallScale j, w s ∈ (closure D)ᶜ}

private theorem measurableSet_exteriorEntry {n : ℕ} (D : Set (Ambient n)) :
    MeasurableSet (exteriorEntry D) := by
  let F (j : ℕ) : Set (Path (Ambient n)) :=
    ⋂ s ∈ Iic (smallScale j), {w | w s ∈ closure D}
  have hClosed (j : ℕ) : IsClosed (F j) :=
    isClosed_biInter fun s _ ↦ isClosed_closure.preimage (continuous_eval_const s)
  have hEntry : exteriorEntry D = ⋂ j : ℕ, (F j)ᶜ := by
    ext z
    simp [F, exteriorEntry]
  rw [hEntry]
  exact MeasurableSet.iInter fun j ↦ (hClosed j).measurableSet.compl

/-- After first exit, Brownian motion almost surely enters the open exterior
before any strictly later time. This includes poles on or outside the boundary. -/
theorem ae_wiener_enters_exterior_after_exit {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hc : HasExteriorCorkscrews D)
    (hFin : ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤) :
    ∀ᵐ w ∂euclideanWiener n p, ∀ t : Time, (exitTime D w).toNNReal < t →
      ∃ s < t, w s ∈ (closure D)ᶜ := by
  let μ := euclideanWiener n p
  let ν := euclideanWiener n 0
  let ω := harmonicMeasure D p
  let restart : Path (Ambient n) → Ambient n × Path (Ambient n) :=
    fun w ↦ (exitPoint D w, futurePath (exitTime D w).toNNReal w)
  have hRestart : Measurable restart := (measurable_exitPoint hD).prodMk
    (measurable_futurePath_stopped (ENNReal.measurable_toNNReal.comp (measurable_exitTime hD)))
  have hω : ω = μ.map (exitPoint D) :=
    (harmonicMeasure_eq_firstExitLaw D p).trans (firstExitLaw_eq_map_of_ae_finiteExit _ _ hFin)
  have hOutside : ∀ᵐ x ∂ω, x ∈ Dᶜ := by
    rw [hω]
    exact (ae_map_iff (p := fun x ↦ x ∈ Dᶜ)
      (measurable_exitPoint hD).aemeasurable hD.measurableSet.compl).2
      (hFin.mono fun _ h ↦ exitPoint_notMem_of_finite hD h)
  let move := fun z : Ambient n × Path (Ambient n) ↦ translatePath z.1 z.2
  have hMeas : MeasurableSet (move ⁻¹' exteriorEntry D) :=
    measurableSet_exteriorEntry D |>.preimage measurable_translatePath
  have hPairs : ∀ᵐ z ∂ω.prod ν, z ∈ move ⁻¹' exteriorEntry D := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hMeas).mpr
    filter_upwards [hOutside] with x hx
    have hNow : ∀ᵐ w ∂euclideanWiener n x, w ∈ exteriorEntry D := by
      by_cases hCl : x ∈ closure D
      · have hFront : x ∈ frontier D := by
          rw [frontier, hD.interior_eq]
          exact ⟨hCl, hx⟩
        exact (ae_wiener_enters_exterior hn hc hFront).mono fun w hw j ↦
          (hw (smallScale j) (smallScale_pos j)).imp fun _ h ↦ ⟨h.1.le, h.2⟩
      · filter_upwards [euclideanWiener_ae_start x] with w hw j
        exact ⟨0, bot_le, by simpa only [hw, mem_compl_iff] using hCl⟩
    rw [← map_translatePath_euclideanWiener x] at hNow
    exact (ae_map_iff (p := fun w ↦ w ∈ exteriorEntry D)
      (measurable_translatePath.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (measurableSet_exteriorEntry D)).mp hNow
  have hJoint : μ.map restart = ω.prod ν := joint_exit_and_future_of_ae_finite p hD hFin
  rw [← hJoint] at hPairs
  have hPath := (ae_map_iff (p := fun z ↦ z ∈ move ⁻¹' exteriorEntry D)
    hRestart.aemeasurable hMeas).mp hPairs
  filter_upwards [hPath] with w hw t ht
  let τ := (exitTime D w).toNNReal
  have hDiff : 0 < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (by exact_mod_cast ht)
  obtain ⟨j, hj⟩ := exists_smallScale_lt hDiff
  obtain ⟨s, hs, hExt⟩ := hw j
  have hSum : τ + s < t := by
    have hs' : (s : ℝ) ≤ smallScale j := by exact_mod_cast hs
    have hSum' : (τ : ℝ) + (s : ℝ) < t := by linarith
    exact_mod_cast hSum'
  refine ⟨τ + s, hSum, ?_⟩
  change translatePath (w τ) (futurePath τ w) s ∈ (closure D)ᶜ at hExt
  rw [translatePath_apply, futurePath_apply,
    show w τ + (w (τ + s) - w τ) = w (τ + s) by abel] at hExt
  exact hExt

/-- Pathwise stability of first-exit times given strict exterior entry
immediately after the limiting exit. -/
theorem tendsto_exitTime_varyingDomains {n : ℕ} {domains : ℕ → Set (Ambient n)}
    {D : Set (Ambient n)} (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (w : Path (Ambient n))
    (hFin : exitTime D w ≠ ⊤) (hStages : ∀ j, exitTime (domains j) w ≠ ⊤)
    (hEntry : ∀ t : Time, (exitTime D w).toNNReal < t →
      ∃ s < t, w s ∈ (closure D)ᶜ) :
    Tendsto (fun j ↦ (exitTime (domains j) w).toNNReal) atTop (𝓝 (exitTime D w).toNNReal) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    have hI : Iic t = Icc 0 t := by ext s; simp
    have hK : IsCompact (w '' Iic t) := (hI ▸ isCompact_Icc).image w.continuous
    have hSub : w '' Iic t ⊆ D := by
      rintro _ ⟨s, hs, rfl⟩
      by_contra hOut
      exact (not_le_of_gt ht) ((exitTime_toNNReal_le_iff_exists hD hFin t).mpr ⟨s, hs, hOut⟩)
    have hInt : w '' Iic t ⊆ interior D := by simpa only [hD.interior_eq] using hSub
    filter_upwards [hSide.1 _ hK hInt] with j hj
    by_contra! hj'
    obtain ⟨s, hs, hOut⟩ := (exitTime_toNNReal_le_iff_exists (hOpen j) (hStages j) t).mp hj'
    exact hOut (hj ⟨s, hs, rfl⟩)
  · intro t ht
    obtain ⟨s, hs, hOut⟩ := hEntry t ht
    have hS : {w s} ⊆ (closure D)ᶜ := singleton_subset_iff.mpr hOut
    filter_upwards [hSide.2 _ isCompact_singleton hS] with j hj
    have hOut' : w s ∉ domains j :=
      fun hIn ↦ hj (mem_singleton _) (subset_closure hIn)
    exact ((exitTime_toNNReal_le_iff_exists (hOpen j) (hStages j) s).mpr
      ⟨s, le_rfl, hOut'⟩).trans_lt hs

/-- Almost-sure convergence of the coupled, actual Brownian first-exit locations. -/
theorem ae_tendsto_exitPoint_varyingDomains {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {domains : ℕ → Set (Ambient n)} {D : Set (Ambient n)}
    (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (hc : HasExteriorCorkscrews D)
    (hFin : ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤)
    (hStages : ∀ j, ∀ᵐ w ∂euclideanWiener n p, exitTime (domains j) w ≠ ⊤) :
    ∀ᵐ w ∂euclideanWiener n p,
      Tendsto (fun j ↦ exitPoint (domains j) w) atTop (𝓝 (exitPoint D w)) := by
  filter_upwards [hFin, ae_all_iff.mpr hStages, ae_wiener_enters_exterior_after_exit hn p hD hc hFin]
    with w hw hws hEntry
  exact w.continuous.continuousAt.tendsto.comp
    (tendsto_exitTime_varyingDomains hOpen hD hSide w hw hws hEntry)

/-- Weak convergence of the actual first-exit probability laws, tested
against bounded continuous functions. -/
theorem tendsto_integral_harmonicMeasure_varyingDomains {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {domains : ℕ → Set (Ambient n)} {D : Set (Ambient n)}
    (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (hc : HasExteriorCorkscrews D)
    (hFin : ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤)
    (hStages : ∀ j, ∀ᵐ w ∂euclideanWiener n p, exitTime (domains j) w ≠ ⊤)
    (test : BoundedContinuousFunction (Ambient n) ℝ) :
    Tendsto (fun j ↦ ∫ x, test x ∂harmonicMeasure (domains j) p) atTop
      (𝓝 (∫ x, test x ∂harmonicMeasure D p)) := by
  have hIntegral (U : Set (Ambient n)) (hU : IsOpen U)
      (hFinite : ∀ᵐ w ∂euclideanWiener n p, exitTime U w ≠ ⊤) :
      (∫ x, test x ∂harmonicMeasure U p) = ∫ w, test (exitPoint U w) ∂euclideanWiener n p := by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hFinite]
    exact integral_map (measurable_exitPoint hU).aemeasurable
      test.continuous.measurable.aestronglyMeasurable
  simp only [hIntegral _ (hOpen _) (hStages _), hIntegral _ hD hFin]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖test‖)
  · intro j
    exact (test.continuous.measurable.comp (measurable_exitPoint (hOpen j))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j ↦ ae_of_all _ fun w ↦ test.norm_coe_le_norm (exitPoint (domains j) w)
  · exact (ae_tendsto_exitPoint_varyingDomains hn p hOpen hD hSide hc hFin hStages).mono
      fun _ hw ↦ test.continuous.continuousAt.tendsto.comp hw

/-- The first-exit kernel indexed by horizontal entrance coordinates. -/
def entranceKernel {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D) :
    Kernel (Ambient n) (Ambient (n + 1)) :=
  ⟨fun x ↦ harmonicMeasure D (planeEmbed x), Measure.measurable_of_measurable_coe _ fun _ hS ↦
    (measurable_harmonicMeasure_apply hD hS).comp (continuous_planeEmbed n).measurable⟩

private theorem entranceKernel_apply {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    (x : Ambient n) : entranceKernel hD x = harmonicMeasure D (planeEmbed x) := rfl

private theorem entranceKernel_isMarkov {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n)) :
    IsMarkovKernel (entranceKernel hD) :=
  ⟨fun x ↦ firstExitLaw_isProbabilityMeasure hD _
    (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) (Fin.last n) hLower)⟩

/-- First-exit measure obtained by integrating actual Brownian exit laws
against Lebesgue measure on the entrance plane. -/
def planarEntranceMeasure {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D) :
    Measure (Ambient (n + 1)) := volume.bind (entranceKernel hD)

/-- The planar flux of a Borel set is the integrated first-exit probability. -/
theorem planarEntranceMeasure_apply {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) :
    planarEntranceMeasure hD A = ∫⁻ x : Ambient n, harmonicMeasure D (planeEmbed x) A :=
  Measure.bind_apply (m := volume) hA (entranceKernel hD).aemeasurable

private theorem dropLast_planeEmbed_eq {n : ℕ} (x : Ambient n) :
    dropLast (planeEmbed x) = x := by
  apply (WithLp.ofLp_injective 2)
  funext i
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) x.ofLp 0 i.castSucc = x.ofLp i
  exact Fin.snoc_castSucc _ _ _

private theorem planarEntranceMeasure_finiteOnCompacts {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : IsCompact Q) (hOut : ∀ x ∉ Q, planeEmbed x ∉ D) :
    IsFiniteMeasureOnCompacts (planarEntranceMeasure hD) := by
  have := entranceKernel_isMarkov hD hLower
  constructor
  intro K hK
  let S := Q ∪ dropLast '' K
  have hS : IsCompact S := hQ.union (hK.image (continuous_dropLast n))
  rw [planarEntranceMeasure_apply hD hK.isClosed.measurableSet]
  refine lt_of_le_of_lt ?_ (hS.measure_lt_top (μ := volume))
  calc
    _ ≤ ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      apply lintegral_mono
      intro x
      change harmonicMeasure D (planeEmbed x) K ≤ S.indicator (fun _ ↦ 1) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, ← entranceKernel_apply hD]
        exact prob_le_one
      · have hxQ : x ∉ Q := fun hxQ ↦ hx (Or.inl hxQ)
        have hxK : planeEmbed x ∉ K := fun hxK ↦ hx (Or.inr ⟨_, hxK, dropLast_planeEmbed_eq x⟩)
        rw [indicator_of_notMem hx, harmonicMeasure_of_notMem hD (hOut x hxQ),
          Measure.dirac_apply' _ hK.isClosed.measurableSet, indicator_of_notMem hxK]
    _ = volume S := by rw [lintegral_indicator hS.isClosed.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, one_mul]

private theorem integral_planarEntranceMeasure {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : IsCompact Q) (hOut : ∀ x ∉ Q, planeEmbed x ∉ D)
    (test : C_c(Ambient (n + 1), ℝ)) :
    (∫ y, test y ∂planarEntranceMeasure hD) =
      ∫ x : Ambient n, ∫ y, test y ∂harmonicMeasure D (planeEmbed x) := by
  have := entranceKernel_isMarkov hD hLower
  have := planarEntranceMeasure_finiteOnCompacts hD hLower hQ hOut
  have hIntegrable := test.integrable (μ := planarEntranceMeasure hD)
  rw [planarEntranceMeasure, Measure.comp_eq_comp_const_apply] at hIntegrable ⊢
  exact Kernel.integral_comp hIntegrable

/-- Vague convergence of the planar entrance flux under compact-side domain
convergence. Off the common compact footprint the entrance poles exit at time zero. -/
theorem tendsto_integral_planarEntranceMeasure_varyingDomains {n : ℕ}
    {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}
    (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (hc : HasExteriorCorkscrews D)
    {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n))
    (hStagesLower : ∀ j, ∀ y ∈ domains j, a ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : IsCompact Q)
    (hOut : ∀ x ∉ Q, planeEmbed x ∉ D)
    (hStagesOut : ∀ j, ∀ x ∉ Q, planeEmbed x ∉ domains j)
    (test : C_c(Ambient (n + 1), ℝ)) :
    Tendsto (fun j ↦ ∫ y, test y ∂planarEntranceMeasure (hOpen j)) atTop
      (𝓝 (∫ y, test y ∂planarEntranceMeasure hD)) := by
  let S := Q ∪ dropLast '' tsupport test
  have hS : IsCompact S := hQ.union (test.hasCompactSupport.image (continuous_dropLast n))
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (hS.measure_lt_top (μ := volume)).ne
  let b := test.toBoundedContinuousFunction
  have hRep (U : Set (Ambient (n + 1))) (hU : IsOpen U)
      (hULower : ∀ y ∈ U, a ≤ y.ofLp (Fin.last n))
      (hUOut : ∀ x ∉ Q, planeEmbed x ∉ U) :
      (∫ y, test y ∂planarEntranceMeasure hU) = ∫ x in S, ∫ y, b y ∂entranceKernel hU x := by
    rw [integral_planarEntranceMeasure hU hULower hQ hUOut]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    change (∫ y, test y ∂harmonicMeasure U (planeEmbed x)) = 0
    have hxQ : x ∉ Q := fun hxQ ↦ hx (Or.inl hxQ)
    have hxSupport : planeEmbed x ∉ tsupport test :=
      fun hxSupport ↦ hx (Or.inr ⟨_, hxSupport, dropLast_planeEmbed_eq x⟩)
    rw [harmonicMeasure_of_notMem hU (hUOut x hxQ), integral_dirac]
    exact image_eq_zero_of_notMem_tsupport hxSupport
  simp only [hRep _ (hOpen _) (hStagesLower _) (hStagesOut _), hRep _ hD hLower hOut]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ ‖b‖)
  · intro j
    exact (b.continuous.stronglyMeasurable.integral_kernel (κ := entranceKernel (hOpen j))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    have := entranceKernel_isMarkov (hOpen j) (hStagesLower j)
    exact ae_of_all _ fun x ↦ b.norm_integral_le_norm (entranceKernel (hOpen j) x)
  · refine ae_of_all _ fun x ↦ ?_
    simpa only [entranceKernel_apply] using
      tendsto_integral_harmonicMeasure_varyingDomains (Nat.zero_lt_succ n) (planeEmbed x)
        hOpen hD hSide hc
        (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound _ (Fin.last n) hLower)
        (fun j ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound _ (Fin.last n)
          (hStagesLower j)) b

private theorem eventually_mem_iff_of_compactSideConvergence {n : ℕ}
    {patches : ℕ → Set (Ambient n)} {A : Set (Ambient n)}
    (hSide : CompactSideConvergence patches A)
    {points : ℕ → Ambient n} {x : Ambient n} (hPoints : Tendsto points atTop (𝓝 x))
    (hx : x ∉ frontier A) :
    ∀ᶠ j in atTop, points j ∈ patches j ↔ x ∈ A := by
  by_cases hxCl : x ∈ closure A
  · have hxIn : x ∈ interior A := by
      by_contra hNot
      exact hx ⟨hxCl, hNot⟩
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxIn
    have hK := (closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hNearby : ∀ᶠ j in atTop, points j ∈ ball x (r / 2) :=
      hPoints.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
    filter_upwards [hSide.1 _ (isCompact_closedBall x (r / 2)) hK, hNearby]
      with j hj hk
    exact iff_of_true (hj (ball_subset_closedBall hk)) (interior_subset hxIn)
  · obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxCl
    have hK := (closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hNearby : ∀ᶠ j in atTop, points j ∈ ball x (r / 2) :=
      hPoints.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
    filter_upwards [hSide.2 _ (isCompact_closedBall x (r / 2)) hK, hNearby] with j hj hk
    exact iff_of_false (fun hin ↦ hj (ball_subset_closedBall hk) (subset_closure hin))
      (fun hin ↦ hxCl (subset_closure hin))

/-- The masses of moving Borel patches converge if the limiting patch has an
exit-null frontier and both sides of the patch persist on compact sets. -/
theorem tendsto_harmonicMeasure_real_varyingPatches {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {domains : ℕ → Set (Ambient n)} {D : Set (Ambient n)}
    (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (hc : HasExteriorCorkscrews D)
    (hFin : ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤)
    (hStages : ∀ j, ∀ᵐ w ∂euclideanWiener n p, exitTime (domains j) w ≠ ⊤)
    {patches : ℕ → Set (Ambient n)} {A : Set (Ambient n)}
    (hPatches : ∀ j, MeasurableSet (patches j)) (hA : MeasurableSet A)
    (hPatchSide : CompactSideConvergence patches A)
    (hNull : harmonicMeasure D p (frontier A) = 0) :
    Tendsto (fun j ↦ (harmonicMeasure (domains j) p).real (patches j)) atTop
      (𝓝 ((harmonicMeasure D p).real A)) := by
  let μ := euclideanWiener n p
  let f (B : Set (Ambient n)) (x : Ambient n) : ℝ := B.indicator (fun _ ↦ 1) x
  have hMeas (B : Set (Ambient n)) (hB : MeasurableSet B) : Measurable (f B) :=
    measurable_const.indicator hB
  have hMap (U : Set (Ambient n)) (hFinite : ∀ᵐ w ∂μ, exitTime U w ≠ ⊤) :
      harmonicMeasure U p = μ.map (exitPoint U) :=
    (harmonicMeasure_eq_firstExitLaw U p).trans (firstExitLaw_eq_map_of_ae_finiteExit _ _ hFinite)
  have hRep (U : Set (Ambient n)) (hU : IsOpen U) (hFinite : ∀ᵐ w ∂μ, exitTime U w ≠ ⊤)
      (B : Set (Ambient n)) (hB : MeasurableSet B) :
      (harmonicMeasure U p).real B = ∫ w, f B (exitPoint U w) ∂μ := by
    rw [← integral_indicator_one hB, hMap U hFinite]
    exact integral_map (measurable_exitPoint hU).aemeasurable (hMeas B hB).aestronglyMeasurable
  have hNullPath : ∀ᵐ w ∂μ, exitPoint D w ∉ frontier A := by
    rw [hMap D hFin] at hNull
    exact (ae_map_iff (measurable_exitPoint hD).aemeasurable isClosed_frontier.measurableSet.compl).mp
      (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull))
  simp only [hRep _ (hOpen _) (hStages _) _ (hPatches _), hRep _ hD hFin _ hA]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · intro j
    exact ((hMeas _ (hPatches j)).comp (measurable_exitPoint (hOpen j))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine ae_of_all μ fun w ↦ ?_
    by_cases hw : exitPoint (domains j) w ∈ patches j <;> simp [f, hw]
  · filter_upwards [ae_tendsto_exitPoint_varyingDomains hn p hOpen hD hSide hc hFin hStages,
      hNullPath] with w hConverges hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_iff_of_compactSideConvergence hPatchSide hConverges hw]
      with j hj
    by_cases hx : exitPoint D w ∈ A
    · simp [f, hx, hj.mpr hx]
    · have hy : exitPoint (domains j) w ∉ patches j := fun hy ↦ hx (hj.mp hy)
      simp [f, hx, hy]

private theorem planarEntranceMeasure_real_eq_setIntegral {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hOut : ∀ x ∉ Q, planeEmbed x ∉ D)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (hPatchOut : ∀ x ∉ Q, planeEmbed x ∉ A) :
    (planarEntranceMeasure hD).real A =
      ∫ x in Q, (harmonicMeasure D (planeEmbed x)).real A := by
  have := entranceKernel_isMarkov hD hLower
  let f := fun x : Ambient n ↦ entranceKernel hD x A
  have hSupport : Function.support f ⊆ Q := by
    intro x hx
    by_contra hxQ
    apply hx
    change harmonicMeasure D (planeEmbed x) A = 0
    rw [harmonicMeasure_of_notMem hD (hOut x hxQ), Measure.dirac_apply' _ hA,
      indicator_of_notMem (hPatchOut x hxQ)]
  have hMeas : Measurable f := (entranceKernel hD).measurable_coe hA
  rw [measureReal_def, planarEntranceMeasure_apply hD hA]
  change (∫⁻ x, f x).toReal = ∫ x in Q, (f x).toReal
  rw [← setLIntegral_eq_of_support_subset hSupport]
  exact (integral_toReal hMeas.aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _)).symm

/-- Null limiting patch frontiers allow moving-patch masses to be read from
the planar flux. All entrance points outside one compact set exit immediately
and lie outside the patches. -/
theorem tendsto_planarEntranceMeasure_real_varyingPatches {n : ℕ}
    {domains : ℕ → Set (Ambient (n + 1))} {D : Set (Ambient (n + 1))}
    (hOpen : ∀ j, IsOpen (domains j)) (hD : IsOpen D)
    (hSide : CompactSideConvergence domains D) (hc : HasExteriorCorkscrews D)
    {a : ℝ} (hLower : ∀ y ∈ D, a ≤ y.ofLp (Fin.last n))
    (hStagesLower : ∀ j, ∀ y ∈ domains j, a ≤ y.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : IsCompact Q)
    (hOut : ∀ x ∉ Q, planeEmbed x ∉ D)
    (hStagesOut : ∀ j, ∀ x ∉ Q, planeEmbed x ∉ domains j)
    {patches : ℕ → Set (Ambient (n + 1))} {A : Set (Ambient (n + 1))}
    (hPatches : ∀ j, MeasurableSet (patches j)) (hA : MeasurableSet A)
    (hPatchSide : CompactSideConvergence patches A)
    (hPatchOut : ∀ x ∉ Q, planeEmbed x ∉ A)
    (hPatchesOut : ∀ j, ∀ x ∉ Q, planeEmbed x ∉ patches j)
    (hNull : planarEntranceMeasure hD (frontier A) = 0) :
    Tendsto (fun j ↦ (planarEntranceMeasure (hOpen j)).real (patches j)) atTop
      (𝓝 ((planarEntranceMeasure hD).real A)) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hQ.measure_lt_top (μ := volume)).ne
  have hNullAtPole : ∀ᵐ x ∂volume, harmonicMeasure D (planeEmbed x) (frontier A) = 0 := by
    rw [planarEntranceMeasure_apply hD isClosed_frontier.measurableSet] at hNull
    exact (lintegral_eq_zero_iff ((measurable_harmonicMeasure_apply hD
      isClosed_frontier.measurableSet).comp (continuous_planeEmbed n).measurable)).mp hNull
  simp only [planarEntranceMeasure_real_eq_setIntegral (hOpen _) (hStagesLower _) (hStagesOut _)
    (hPatches _) (hPatchesOut _), planarEntranceMeasure_real_eq_setIntegral hD hLower hOut hA hPatchOut]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · intro j
    exact (((entranceKernel (hOpen j)).measurable_coe (hPatches j)).ennreal_toReal).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    have := entranceKernel_isMarkov (hOpen j) (hStagesLower j)
    refine ae_of_all _ fun x ↦ ?_
    change |(entranceKernel (hOpen j) x (patches j)).toReal| ≤ 1
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · filter_upwards [ae_restrict_of_ae hNullAtPole] with x hx
    exact tendsto_harmonicMeasure_real_varyingPatches (Nat.zero_lt_succ n) (planeEmbed x)
      hOpen hD hSide hc
      (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound _ (Fin.last n) hLower)
      (fun j ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound _ (Fin.last n)
        (hStagesLower j)) hPatches hA hPatchSide hx

end

end Harmonic
