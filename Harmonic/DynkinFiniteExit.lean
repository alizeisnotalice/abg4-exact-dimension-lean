module

public import Harmonic.DynkinGenerator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dynkin's formula at almost surely finite first exits

For signed generators an integrable absolute occupation dominates the
truncations. For generators nonnegative on the domain, the bounded test
controls the truncated occupations, giving integrability by monotone convergence.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Laplacian

public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

/-- Occupation of a test along a path until its first exit.
On paths with infinite lifetime the convention is to return zero. -/
@[expose] def exitOccupation (domain : Set (Ambient n)) (g : Ambient n → ℝ)
    (path : Path (Ambient n)) : ℝ :=
  ∫ s in (0 : ℝ)..((exitTime domain path).toNNReal : ℝ), g (path (Real.toNNReal s))

theorem measurable_exitOccupation {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hg : Measurable g) : Measurable (exitOccupation domain g) :=
  measurable_path_occupation (measurable_exitTime hD).ennreal_toNNReal hg

private theorem boundedExitTime_le_exitTime_toNNReal {domain : Set (Ambient n)}
    (T : Time) (path : Path (Ambient n)) (hFin : exitTime domain path ≠ ⊤) :
    boundedExitTime domain T path ≤ (exitTime domain path).toNNReal := by
  rw [← ENNReal.coe_le_coe, coe_boundedExitTime, ENNReal.coe_toNNReal hFin]
  exact min_le_left _ _

private theorem boundedExitTime_mono {domain : Set (Ambient n)} (path : Path (Ambient n)) :
    Monotone (fun T ↦ boundedExitTime domain T path) := by
  intro T U hTU
  rw [← ENNReal.coe_le_coe, coe_boundedExitTime, coe_boundedExitTime]
  exact min_le_min_left _ (ENNReal.coe_le_coe.mpr hTU)

private theorem eventually_boundedExitTime_eq {domain : Set (Ambient n)}
    (path : Path (Ambient n)) (hFin : exitTime domain path ≠ ⊤) :
    ∀ᶠ m : ℕ in atTop, boundedExitTime domain (m : Time) path = (exitTime domain path).toNNReal := by
  have hCast : Tendsto (fun m : ℕ ↦ (m : Time)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually (eventually_ge_atTop (exitTime domain path).toNNReal)]
    with m hm
  have hm' := ENNReal.coe_le_coe.mpr hm
  rw [ENNReal.coe_toNNReal hFin] at hm'
  simp only [boundedExitTime, min_eq_left hm']

private def truncOccupation (domain : Set (Ambient n)) (g : Ambient n → ℝ)
    (m : ℕ) (path : Path (Ambient n)) : ℝ :=
  ∫ s in (0 : ℝ)..(boundedExitTime domain (m : Time) path : ℝ), g (path (Real.toNNReal s))

private theorem measurable_truncOccupation {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hg : Measurable g) (m : ℕ) :
    Measurable (truncOccupation domain g m) :=
  measurable_path_occupation (measurable_boundedExitTime hD _) hg

private theorem truncOccupation_eventually_eq {domain : Set (Ambient n)}
    (g : Ambient n → ℝ) (path : Path (Ambient n)) (hFin : exitTime domain path ≠ ⊤) :
    ∀ᶠ m : ℕ in atTop, truncOccupation domain g m path = exitOccupation domain g path :=
  (eventually_boundedExitTime_eq path hFin).mono fun _ hm ↦ by
    simp only [truncOccupation, exitOccupation, hm]

private theorem norm_truncOccupation_le {domain : Set (Ambient n)} {g : Ambient n → ℝ}
    (hg : Continuous g) (m : ℕ) (path : Path (Ambient n))
    (hFin : exitTime domain path ≠ ⊤) :
    ‖truncOccupation domain g m path‖ ≤ exitOccupation domain (fun x ↦ |g x|) path := by
  let T := boundedExitTime domain (m : Time) path
  let τ := (exitTime domain path).toNNReal
  let u (s : ℝ) := |g (path (Real.toNNReal s))|
  have hT : (T : ℝ) ≤ (τ : ℝ) := by
    exact_mod_cast boundedExitTime_le_exitTime_toNNReal (m : Time) path hFin
  have hu : Continuous u := ((hg.comp path.continuous).comp continuous_real_toNNReal).abs
  change ‖∫ s in (0 : ℝ)..(T : ℝ), g (path (Real.toNNReal s))‖ ≤
    ∫ s in (0 : ℝ)..(τ : ℝ), u s
  rw [Real.norm_eq_abs]
  refine (intervalIntegral.abs_integral_le_integral_abs T.coe_nonneg).trans ?_
  change (∫ s in (0 : ℝ)..(T : ℝ), u s) ≤ ∫ s in (0 : ℝ)..(τ : ℝ), u s
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le τ.coe_nonneg]
  exact setIntegral_mono_set (hu.intervalIntegrable 0 (τ : ℝ)).1
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hT))

/-- Dynkin's formula at an almost surely finite exit when the absolute
generator occupation is integrable. -/
theorem dynkin_exit_of_stepEstimate (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain)
    (hFin : ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤)
    {f g : Ambient n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F G K : ℝ} (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G) (hK : 0 ≤ K)
    (hstep : ∀ x (h : Time), |(∫ path, f (path h) ∂euclideanWiener n x) -
      f x - (h : ℝ) * g x| ≤ K * (Real.sqrt (h : ℝ)) ^ 3)
    (hAbs : Integrable (exitOccupation domain (fun x ↦ |g x|)) (euclideanWiener n pole)) :
    (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) - f pole =
      ∫ path, exitOccupation domain g path ∂euclideanWiener n pole := by
  let μ := euclideanWiener n pole
  let q (m : ℕ) (path : Path (Ambient n)) := f (path (boundedExitTime domain (m : Time) path))
  have hq_meas (m : ℕ) : Measurable (q m) :=
    hf.measurable.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_boundedExitTime hD _)))
  have hq_lim : Tendsto (fun m ↦ ∫ path, q m path ∂μ) atTop
      (𝓝 (∫ path, f (exitPoint domain path) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ F)
      (fun m ↦ (hq_meas m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ Eventually.of_forall fun path ↦ by
        simpa only [Real.norm_eq_abs] using hF (path (boundedExitTime domain (m : Time) path)))
      (hFin.mono fun path h ↦ tendsto_const_nhds.congr'
        ((eventually_boundedExitTime_eq path h).mono fun m hm ↦
          by simp only [q, exitPoint, hm]))
  have hOcc_lim : Tendsto (fun m ↦ ∫ path, truncOccupation domain g m path ∂μ) atTop
      (𝓝 (∫ path, exitOccupation domain g path ∂μ)) :=
    tendsto_integral_of_dominated_convergence (exitOccupation domain fun x ↦ |g x|)
      (fun m ↦ (measurable_truncOccupation hD hg.measurable m).aestronglyMeasurable) hAbs
      (fun m ↦ hFin.mono fun path h ↦ norm_truncOccupation_le hg m path h)
      (hFin.mono fun path h ↦ tendsto_const_nhds.congr'
        ((truncOccupation_eventually_eq g path h).mono fun _ hm ↦ hm.symm))
  have hq_sub := hq_lim.sub (tendsto_const_nhds (x := f pole))
  have hOcc' := hOcc_lim.congr fun m : ℕ ↦
    (dynkin_boundedExit_of_stepEstimate pole hD (m : Time) hf hg hF hG hK hstep).symm
  exact tendsto_nhds_unique hq_sub hOcc'

private theorem ae_nonneg_before_exit {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hgD : ∀ x ∈ domain, 0 ≤ g x) (path : Path (Ambient n))
    {T : Time} (hT : (T : ℝ≥0∞) ≤ exitTime domain path) :
    ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), 0 ≤ g (path (Real.toNNReal s)) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ ?_)
  have hsT : Real.toNNReal s < T := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  have hsExit := (ENNReal.coe_lt_coe.mpr hsT).trans_le hT
  apply hgD
  by_contra hOutside
  exact (not_le_of_gt hsExit) ((exitTime_le_iff_exists hD path _).2 ⟨_, le_rfl, hOutside⟩)

private theorem coe_boundedExitTime_le_exit {domain : Set (Ambient n)}
    (T : Time) (path : Path (Ambient n)) :
    (boundedExitTime domain T path : ℝ≥0∞) ≤ exitTime domain path := by
  rw [coe_boundedExitTime]
  exact min_le_left _ _

private theorem truncOccupation_nonneg {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hgD : ∀ x ∈ domain, 0 ≤ g x) (m : ℕ)
    (path : Path (Ambient n)) : 0 ≤ truncOccupation domain g m path := by
  rw [truncOccupation, intervalIntegral.integral_of_le (boundedExitTime domain (m : Time) path).coe_nonneg]
  exact integral_nonneg_of_ae (ae_nonneg_before_exit hD hgD path
    (coe_boundedExitTime_le_exit (m : Time) path))

private theorem truncOccupation_mono {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hg : Continuous g) (hgD : ∀ x ∈ domain, 0 ≤ g x)
    (path : Path (Ambient n)) : Monotone (fun m ↦ truncOccupation domain g m path) := by
  intro m k hmk
  let T := boundedExitTime domain (m : Time) path
  let U := boundedExitTime domain (k : Time) path
  let u (s : ℝ) := g (path (Real.toNNReal s))
  have hTU : (T : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast boundedExitTime_mono path (Nat.cast_le.mpr hmk)
  have hu : Continuous u := (hg.comp path.continuous).comp continuous_real_toNNReal
  change (∫ s in (0 : ℝ)..(T : ℝ), u s) ≤ ∫ s in (0 : ℝ)..(U : ℝ), u s
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le U.coe_nonneg]
  exact setIntegral_mono_set (hu.intervalIntegrable _ _).1
    (ae_nonneg_before_exit hD hgD path (coe_boundedExitTime_le_exit (k : Time) path))
    (Eventually.of_forall (Ioc_subset_Ioc_right hTU))

/-- A nonnegative generator is unchanged by taking absolute values inside
its occupation integral up to the exit, including exits at time zero. -/
theorem exitOccupation_abs_eq_of_nonneg {domain : Set (Ambient n)} (hD : IsOpen domain)
    {g : Ambient n → ℝ} (hgD : ∀ x ∈ domain, 0 ≤ g x) (path : Path (Ambient n)) :
    exitOccupation domain (fun x ↦ |g x|) path = exitOccupation domain g path := by
  simp only [exitOccupation, intervalIntegral.integral_of_le (exitTime domain path).toNNReal.coe_nonneg]
  apply integral_congr_ae
  exact (ae_nonneg_before_exit hD hgD path ENNReal.coe_toNNReal_le_self).mono
    fun _ hs ↦ abs_of_nonneg hs

/-- For a generator nonnegative throughout the domain, boundedness of the
test itself ensures integrability at an almost surely finite exit. -/
theorem dynkin_exit_of_stepEstimate_nonneg (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain)
    (hFin : ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤)
    {f g : Ambient n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F G K : ℝ} (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G) (hK : 0 ≤ K)
    (hstep : ∀ x (h : Time), |(∫ path, f (path h) ∂euclideanWiener n x) -
      f x - (h : ℝ) * g x| ≤ K * (Real.sqrt (h : ℝ)) ^ 3)
    (hgD : ∀ x ∈ domain, 0 ≤ g x) :
    Integrable (exitOccupation domain g) (euclideanWiener n pole) ∧
      (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) - f pole =
        ∫ path, exitOccupation domain g path ∂euclideanWiener n pole := by
  let μ := euclideanWiener n pole
  let u := truncOccupation domain g
  let v := exitOccupation domain g
  have hNN (m : ℕ) (path : Path (Ambient n)) : 0 ≤ u m path := truncOccupation_nonneg hD hgD m path
  have hMono (path : Path (Ambient n)) : Monotone (fun m ↦ u m path) :=
    truncOccupation_mono hD hg hgD path
  have hEq : ∀ᵐ path ∂μ, (⨆ m, ENNReal.ofReal (u m path)) = ENNReal.ofReal (v path) := by
    filter_upwards [hFin] with path hPath
    obtain ⟨M, hM⟩ := eventually_atTop.1 (truncOccupation_eventually_eq g path hPath)
    refine le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · exact (hMono path (le_max_left m M)).trans (hM (max m M) (le_max_right m M)).le
    · exact le_iSup_of_le M (ENNReal.ofReal_le_ofReal (hM M le_rfl).ge)
  have hNN' : 0 ≤ᵐ[μ] v := by
    filter_upwards [hFin] with path hPath
    obtain ⟨m, hm⟩ := (truncOccupation_eventually_eq g path hPath).exists
    exact (hNN m path).trans hm.le
  have hIntB (m : ℕ) : (∫ path, u m path ∂μ) ≤ 2 * F := by
    have hDyn : (∫ path, f (path (boundedExitTime domain (m : Time) path)) ∂μ) -
        f pole = ∫ path, u m path ∂μ :=
      dynkin_boundedExit_of_stepEstimate pole hD (m : Time) hf hg hF hG hK hstep
    rw [← hDyn]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := F)
      (f := fun path ↦ f (path (boundedExitTime domain (m : Time) path)))
      (Eventually.of_forall fun path ↦ by
        simpa only [Real.norm_eq_abs] using hF (path (boundedExitTime domain (m : Time) path)))
    have hBound : |∫ path, f (path (boundedExitTime domain (m : Time) path)) ∂μ| ≤ F := by
      simpa [Real.norm_eq_abs] using h
    linarith [(abs_le.mp hBound).2, (abs_le.mp (hF pole)).1]
  have hInt : Integrable v μ := by
    refine ⟨(measurable_exitOccupation hD hg.measurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNN').2 ?_⟩
    calc
      (∫⁻ path, ENNReal.ofReal (v path) ∂μ) =
          ∫⁻ path, ⨆ m, ENNReal.ofReal (u m path) ∂μ :=
        lintegral_congr_ae (hEq.mono fun _ h ↦ h.symm)
      _ = ⨆ m, ∫⁻ path, ENNReal.ofReal (u m path) ∂μ := by
        exact lintegral_iSup
          (fun m ↦ (measurable_truncOccupation hD hg.measurable m).ennreal_ofReal)
          (fun m k hmk path ↦ ENNReal.ofReal_le_ofReal (hMono path hmk))
      _ ≤ ENNReal.ofReal (2 * F) := by
        refine iSup_le fun m ↦ ?_
        have hTrInt : Integrable (u m) μ :=
          integrable_boundedExit_occupation hD (m : Time) hg.measurable hG μ
        rw [← ofReal_integral_eq_lintegral_ofReal hTrInt (Eventually.of_forall (hNN m))]
        exact ENNReal.ofReal_le_ofReal (hIntB m)
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ⟨hInt, dynkin_exit_of_stepEstimate pole hD hFin hf hg hF hG hK hstep
    (hInt.congr (Eventually.of_forall fun path ↦
      (exitOccupation_abs_eq_of_nonneg hD hgD path).symm))⟩

/-- Dynkin's formula for a compactly supported C³ test with integrable
absolute half-Laplacian occupation. -/
theorem dynkin_exit_laplacian_compactSupport (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain)
    (hFin : ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤)
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f) (hcompact : HasCompactSupport f)
    (hAbs : Integrable (exitOccupation domain (fun x ↦ |(Δ f) x / 2|))
      (euclideanWiener n pole)) :
    (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) - f pole =
      ∫ path, exitOccupation domain (fun x ↦ (Δ f) x / 2) path ∂euclideanWiener n pole := by
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hcompact
  have hΔ := continuous_laplacian_of_contDiff (hf.of_le (by decide))
  obtain ⟨G, hG⟩ := hΔ.bounded_above_of_compact_support (hasCompactSupport_laplacian hcompact)
  obtain ⟨K, hK, hstep⟩ := gaussianGenerator_estimate_compactSupport hf hcompact
  refine dynkin_exit_of_stepEstimate pole hD hFin hf.continuous
    (hΔ.div_const 2) (F := F) (G := G / 2) ?_ ?_ hK hstep hAbs
  · simpa only [Real.norm_eq_abs] using hF
  · intro x
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hG x) (by norm_num)

/-- Dynkin's formula for the nonnegative half-Laplacian of a bounded C³
test with bounded third derivative and bounded half-Laplacian. -/
theorem dynkin_exit_laplacian_nonneg (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain)
    (hFin : ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤)
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f) {F G C : ℝ}
    (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |(Δ f) x / 2| ≤ G)
    (hC : 0 ≤ C) (h₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C)
    (hΔD : ∀ x ∈ domain, 0 ≤ (Δ f) x / 2) :
    Integrable (exitOccupation domain (fun x ↦ (Δ f) x / 2)) (euclideanWiener n pole) ∧
      (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) - f pole =
        ∫ path, exitOccupation domain (fun x ↦ (Δ f) x / 2) path ∂euclideanWiener n pole := by
  obtain ⟨K, hK, hstep⟩ := gaussianGenerator_estimate_contDiff hf hF hC h₃
  have hΔ := continuous_laplacian_of_contDiff (hf.of_le (by decide))
  exact dynkin_exit_of_stepEstimate_nonneg pole hD hFin hf.continuous (hΔ.div_const 2)
    hF hG hK hstep hΔD

end

end Harmonic
