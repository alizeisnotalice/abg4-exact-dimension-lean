module

public import Harmonic.InteriorHarnack
public import Harmonic.DynkinFiniteExit
public import Harmonic.HalfSpaceExit
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bounded Brownian exit potentials

The kernel mean identities act on bounded measurable functions. A radial
smooth convolution agrees with the exit potential locally, and Dynkin's
formula detects its harmonicity along sufficiently small exit balls.
-/

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff Laplacian Convolution RealInnerProductSpace

@[expose] public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

/-- The Brownian extension of a real boundary test, evaluated at the pole. -/
def exitPotential (D : Set (Ambient n)) (f : Ambient n → ℝ) (p : Ambient n) : ℝ :=
  ∫ y, f y ∂harmonicMeasure D p

private theorem exitMass_le_one {D : Set (Ambient n)} (hD : IsOpen D) (p : Ambient n) :
    harmonicMeasure D p univ ≤ 1 := by
  rw [harmonicMeasure_apply_eq_exitEvent p hD MeasurableSet.univ,
    ← measure_univ (μ := euclideanWiener n p)]
  exact measure_mono (subset_univ _)

private theorem exitMeasure_finite {D : Set (Ambient n)} (hD : IsOpen D) (p : Ambient n) :
    IsFiniteMeasure (harmonicMeasure D p) :=
  ⟨(exitMass_le_one hD p).trans_lt ENNReal.one_lt_top⟩

private def exitKernel {D : Set (Ambient n)} (hD : IsOpen D) : Kernel (Ambient n) (Ambient n) :=
  ⟨harmonicMeasure D, Measure.measurable_of_measurable_coe _
    (fun _ hA => measurable_harmonicMeasure_apply hD hA)⟩

private instance {D : Set (Ambient n)} (hD : IsOpen D) : IsFiniteKernel (exitKernel hD) :=
  ⟨⟨1, ENNReal.one_lt_top, exitMass_le_one hD⟩⟩

theorem measurable_exitPotential {D : Set (Ambient n)} (hD : IsOpen D)
    {f : Ambient n → ℝ} (hf : Measurable f) : Measurable (exitPotential D f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := exitKernel hD)).measurable

theorem norm_exitPotential_le {D : Set (Ambient n)} (hD : IsOpen D)
    {f : Ambient n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ y, ‖f y‖ ≤ M)
    (p : Ambient n) : ‖exitPotential D f p‖ ≤ M := by
  let := exitMeasure_finite hD p
  calc
    _ ≤ M * (harmonicMeasure D p).real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hf)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
      (by simpa only [measureReal_def, ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (exitMass_le_one hD p)) hM
    _ = M := mul_one _

private theorem integral_of_kernel_mean {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsFiniteMeasure ν] (K : Kernel X Y) [IsFiniteKernel K]
    (μ : Measure Y) (hK : ∀ A, MeasurableSet A → μ A = ∫⁻ x, K x A ∂ν)
    {f : Y → ℝ} (hf : Integrable f μ) :
    ∫ y, f y ∂μ = ∫ x, ∫ y, f y ∂K x ∂ν := by
  let κ := Kernel.const Unit ν
  have heq : μ = (K ∘ₖ κ) () := Measure.ext fun A hA => by
    rw [hK A hA, Kernel.comp_apply' _ _ _ hA]
    rfl
  rw [heq, Kernel.integral_comp (heq ▸ hf)]
  rfl

private theorem measurable_centerSphere (p : Ambient n) (r : ℝ) : Measurable (centerSphere p r) := by
  unfold centerSphere
  fun_prop

/-- Spherical averaging of the exit potential for bounded Borel data. -/
theorem exitPotential_sphere_mean (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ D) :
    exitPotential D f p =
      ∫ x : UnitSphere n, exitPotential D f (centerSphere p r x) ∂unitSphereProbability n := by
  let ν := unitSphereProbability n
  let K : Kernel (UnitSphere n) (Ambient n) :=
    ⟨fun x => harmonicMeasure D (centerSphere p r x),
      (exitKernel hD).measurable.comp (measurable_centerSphere p r)⟩
  let : IsFiniteMeasure ν := ⟨by
    change unitSphereProbability n univ < ⊤
    calc
      _ = ((unitSphereProbability n).map (centerSphere p r)) univ := by
        rw [Measure.map_apply (measurable_centerSphere p r) MeasurableSet.univ, preimage_univ]
      _ = harmonicMeasure (ball p r) p univ := by
        rw [harmonicMeasure_ball_center_eq_map_unitSphereProbability hn p hr]
      _ < ⊤ := (exitMass_le_one isOpen_ball p).trans_lt ENNReal.one_lt_top
    ⟩
  let : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun x => exitMass_le_one hD _⟩⟩
  let := exitMeasure_finite hD p
  exact integral_of_kernel_mean ν K (harmonicMeasure D p)
    (fun _ hA => harmonicMeasure_sphere_mean hn hD hA hFin p hr hBall)
    ((integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hM))

/-- Volume averaging of the exit potential for bounded Borel data. -/
theorem exitPotential_ball_mean (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ D) :
    ∫ x in ball p r, exitPotential D f x =
      (volume : Measure (Ambient n)).real (ball p r) * exitPotential D f p := by
  let c := (volume : Measure (Ambient n)) (ball p r)
  let ν := (volume : Measure (Ambient n)).restrict (ball p r)
  have hc : c ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hc.lt_top⟩
  let := exitMeasure_finite hD p
  have hint : Integrable f (harmonicMeasure D p) :=
    (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hM)
  have hK (A : Set (Ambient n)) (hA : MeasurableSet A) :
      (c • harmonicMeasure D p) A = ∫⁻ x, exitKernel hD x A ∂ν := by
    rw [smul_apply, smul_eq_mul, mul_comm]
    exact (harmonicMeasure_ball_mean hn hD hA hFin p hr hBall).symm
  have heq := integral_of_kernel_mean ν (exitKernel hD) (c • harmonicMeasure D p) hK
    (hint.smul_measure hc)
  rw [integral_smul_measure, smul_eq_mul] at heq
  exact heq.symm

private def radialParameter (r t : ℝ) : ℝ := Real.smoothTransition (r ^ 2 - t ^ 2)

private def rawRadialBump (r : ℝ) (x : Ambient n) : ℝ := radialParameter r ‖x‖

private theorem rawRadialBump_contDiff (r : ℝ) : ContDiff ℝ ∞ (rawRadialBump (n := n) r) := by
  unfold rawRadialBump radialParameter
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem rawRadialBump_nonneg (r : ℝ) (x : Ambient n) : 0 ≤ rawRadialBump r x :=
  Real.smoothTransition.nonneg _

private theorem radialParameter_zero {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) :
    radialParameter r t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by gcongr))

private theorem rawRadialBump_hasCompactSupport {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (rawRadialBump (n := n) r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ambient n) r)
  intro x hx
  apply radialParameter_zero hr.le
  have h : ¬ ‖x‖ ≤ r := by simpa only [mem_closedBall_zero_iff, mem_compl_iff] using hx
  exact (lt_of_not_ge h).le

private theorem integral_rawRadialBump_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ x : Ambient n, rawRadialBump r x := by
  apply (integral_pos_iff_support_of_nonneg (rawRadialBump_nonneg r)
    ((rawRadialBump_contDiff r).continuous.integrable_of_hasCompactSupport
      (rawRadialBump_hasCompactSupport hr))).mpr
  refine (measure_ball_pos (μ := volume) (0 : Ambient n) hr).trans_le (measure_mono ?_)
  intro x hx
  rw [mem_ball_zero_iff] at hx
  change Real.smoothTransition (r ^ 2 - ‖x‖ ^ 2) ≠ 0
  intro hz
  have hle := Real.smoothTransition.zero_iff_nonpos.mp hz
  nlinarith [norm_nonneg x]

private def originPolar (z : UnitSphere n × Ioi (0 : ℝ)) : Ambient n :=
  (z.2 : ℝ) • (z.1 : Ambient n)

private theorem measurable_originPolar : Measurable (originPolar (n := n)) := by
  unfold originPolar
  fun_prop

private theorem map_originPolar (hn : 0 < n) :
    (((volume : Measure (Ambient n)).toSphere).prod (Measure.volumeIoiPow (n - 1))).map
      (originPolar (n := n)) = volume := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := ({0}ᶜ : Set (Ambient n))
  let H := homeomorphUnitSphereProd (Ambient n)
  let vol : Measure (Ambient n) := volume
  have hpolar : (vol.comap (Subtype.val : A → Ambient n)).map H =
      vol.toSphere.prod (Measure.volumeIoiPow (n - 1)) := by
    simpa [H, A, finrank_euclideanSpace] using
      (Measure.measurePreserving_homeomorphUnitSphereProd vol).map_eq
  have he : MeasurableEmbedding (Subtype.val : A → Ambient n) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hcomp : originPolar ∘ H = (Subtype.val : A → Ambient n) := by
    funext x
    have hx := congrArg Subtype.val (H.symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hx
    exact hx
  rw [← hpolar, Measure.map_map measurable_originPolar H.measurable, hcomp,
    he.map_comap, Subtype.range_coe, restrict_compl_singleton]

private theorem rawRadialBump_originPolar (r : ℝ) (z : UnitSphere n × Ioi (0 : ℝ)) :
    rawRadialBump r (originPolar z) = radialParameter r z.2 := by
  have h : ‖(z.1 : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.1 z.1.2
  simp [rawRadialBump, originPolar, norm_smul, Real.norm_of_nonneg z.2.2.le, h]

private theorem integral_radial_mul_of_sphere_mean (hn : 0 < n) {u : Ambient n → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M) (p : Ambient n)
    {R : ℝ} (hR : 0 < R)
    (hmean : ∀ r, 0 < r → r < R →
      ∫ z : UnitSphere n, u (centerSphere p r z) ∂unitSphereProbability n = u p) :
    (∫ y, rawRadialBump R y * u (p+y)) = (∫ y : Ambient n, rawRadialBump R y) * u p := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let σ := (volume : Measure (Ambient n)).toSphere
  let ρ := Measure.volumeIoiPow (n - 1)
  let c := σ univ
  have hc : c ≠ 0 := fun h => Measure.toSphere_ne_zero _ (Measure.measure_univ_eq_zero.1 h)
  have hσ : c • unitSphereProbability n = σ := by
    change c • (c⁻¹ • σ) = σ
    rw [smul_smul, ENNReal.mul_inv_cancel hc (measure_ne_top _ _), one_smul]
  have hmean' (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ∫ z : UnitSphere n, u (centerSphere p r z) ∂σ = c.toReal * u p := by
    rw [← hσ, integral_smul_measure, smul_eq_mul, hmean r hr hrR]
  let A (y : Ambient n) := rawRadialBump R y * u (p+y)
  let B (y : Ambient n) := rawRadialBump R y * u p
  have hφ : Integrable (rawRadialBump (n := n) R) :=
    (rawRadialBump_contDiff R).continuous.integrable_of_hasCompactSupport
      (rawRadialBump_hasCompactSupport hR)
  have hA : Integrable A := by
    apply (hφ.mul_const M).mono'
      (hφ.aestronglyMeasurable.mul (hu.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      change ‖rawRadialBump R y * u (p+y)‖ ≤ rawRadialBump R y * M
      rw [norm_mul, Real.norm_of_nonneg (rawRadialBump_nonneg R y)]
      exact mul_le_mul_of_nonneg_left (hM _) (rawRadialBump_nonneg _ _)
  have hB : Integrable B := hφ.mul_const (u p)
  have hm : (σ.prod ρ).map (originPolar (n := n)) = volume := map_originPolar hn
  have hAp : Integrable (A ∘ originPolar) (σ.prod ρ) :=
    (hm.symm ▸ hA).comp_measurable measurable_originPolar
  have hBp : Integrable (B ∘ originPolar) (σ.prod ρ) :=
    (hm.symm ▸ hB).comp_measurable measurable_originPolar
  rw [← integral_mul_const]
  change (∫ y, A y) = ∫ y, B y
  calc
    _ = ∫ z, (A ∘ originPolar) z ∂σ.prod ρ := by
      rw [← hm, integral_map measurable_originPolar.aemeasurable (hm.symm ▸ hA).aestronglyMeasurable]
      rfl
    _ = ∫ t, ∫ z, A (originPolar (z, t)) ∂σ ∂ρ := integral_prod_symm _ hAp
    _ = ∫ t, ∫ z, B (originPolar (z, t)) ∂σ ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [A, B, rawRadialBump_originPolar]
        by_cases ht : (t : ℝ) < R
        · change (∫ z : UnitSphere n, radialParameter R t * u (centerSphere p t z) ∂σ) =
            ∫ _ : UnitSphere n, radialParameter R t * u p ∂σ
          rw [integral_const_mul, hmean' (t : ℝ) t.2 ht, integral_const, smul_eq_mul]
          change radialParameter R t * (c.toReal * u p) = c.toReal * (radialParameter R t * u p)
          ring
        · simp only [radialParameter_zero hR.le (not_lt.mp ht), zero_mul, integral_zero]
    _ = ∫ z, (B ∘ originPolar) z ∂σ.prod ρ := (integral_prod_symm _ hBp).symm
    _ = _ := by
      rw [← hm, integral_map measurable_originPolar.aemeasurable (hm.symm ▸ hB).aestronglyMeasurable]
      rfl

private def smoothExitApproximation (D : Set (Ambient n)) (f : Ambient n → ℝ)
    (R : ℝ) : Ambient n → ℝ :=
  fun p => (rawRadialBump R ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] exitPotential D f) p /
    (∫ y : Ambient n, rawRadialBump R y)

private theorem smoothExitApproximation_contDiff {D : Set (Ambient n)}
    (hD : IsOpen D) {f : Ambient n → ℝ} (hf : Measurable f)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ y, ‖f y‖ ≤ M) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (smoothExitApproximation D f R) := by
  have hloc : LocallyIntegrable (exitPotential D f) volume :=
    (locallyIntegrable_const M).mono (measurable_exitPotential hD hf).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg hM₀]
        exact norm_exitPotential_le hD hM₀ hM p)
  exact ((rawRadialBump_hasCompactSupport (n := n) hR).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (rawRadialBump_contDiff R) hloc).div_const _

private theorem smoothExitApproximation_eq (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ y, ‖f y‖ ≤ M)
    (p : Ambient n) {R : ℝ} (hR : 0 < R) (hBall : ball p R ⊆ D) :
    smoothExitApproximation D f R p = exitPotential D f p := by
  let u := exitPotential D f
  have hmean (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ∫ z : UnitSphere n, u (centerSphere p r z) ∂unitSphereProbability n = u p :=
    (exitPotential_sphere_mean hn hD hFin hf hM p hr ((ball_subset_ball hrR.le).trans hBall)).symm
  have hh := integral_radial_mul_of_sphere_mean hn (measurable_exitPotential hD hf)
    (norm_exitPotential_le hD hM₀ hM) p hR hmean
  change (∫ y : Ambient n, rawRadialBump R y * u (p - y)) /
    (∫ y : Ambient n, rawRadialBump R y) = u p
  have he := integral_neg_eq_self (μ := volume)
    (f := fun y : Ambient n => rawRadialBump R y * u (p - y))
  have hs (y : Ambient n) : rawRadialBump R (-y) = rawRadialBump R y := by
    simp only [rawRadialBump, norm_neg]
  simp only [hs, sub_neg_eq_add] at he
  rw [← he]
  change (∫ y : Ambient n, rawRadialBump R y * u (p + y)) / _ = _
  rw [hh, mul_comm, mul_div_cancel_right₀ _ (integral_rawRadialBump_pos (n := n) hR).ne']

/-- The exit extension of bounded Borel data is smooth inside the domain. -/
theorem contDiffOn_exitPotential (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) :
    ContDiffOn ℝ ∞ (exitPotential D f) D := by
  intro p hp
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0)
  obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp hD p hp
  have hR2 : 0 < R / 2 := by positivity
  have heq : exitPotential D f =ᶠ[𝓝 p] smoothExitApproximation D f (R / 2) := by
    filter_upwards [ball_mem_nhds p hR2] with q hq
    symm
    refine smoothExitApproximation_eq hn hD hFin hf hM₀ hM q hR2 (fun y hy => hB ?_)
    have h := dist_triangle y q p
    rw [mem_ball] at hq hy ⊢
    linarith
  exact ((smoothExitApproximation_contDiff hD hf hM₀ hM hR2).contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The exit extension has the mean value property for the actual stopped
Brownian motion on each contained ball. -/
theorem exitPotential_ball_exit_mean (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ D) :
    (∫ γ, exitPotential D f (exitPoint (ball p r) γ) ∂euclideanWiener n p) =
      exitPotential D f p := by
  have hu := measurable_exitPotential hD hf
  rw [← integral_map (measurable_exitPoint isOpen_ball).aemeasurable hu.aestronglyMeasurable,
    ← firstExitLaw_eq_map_of_ae_finiteExit _ (ball p r)
      (euclideanWiener_ae_finiteExit hn p isBounded_ball),
    ← harmonicMeasure_eq_firstExitLaw,
    harmonicMeasure_ball_center_eq_map_unitSphereProbability hn p hr,
    integral_map (measurable_centerSphere p r).aemeasurable hu.aestronglyMeasurable]
  exact (exitPotential_sphere_mean hn hD hFin hf hM p hr hBall).symm

private theorem exitOccupation_pos_of_pos {D : Set (Ambient n)} (hD : IsOpen D)
    {g : Ambient n → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε)
    (hDg : ∀ x ∈ D, ε ≤ g x) (γ : Path (Ambient n)) (hstart : γ 0 ∈ D)
    (hFin : exitTime D γ ≠ ⊤) :
    0 < exitOccupation D g γ := by
  let τ := (exitTime D γ).toNNReal
  have hpos : 0 < exitTime D γ := by
    apply lt_of_not_ge
    intro h
    have h' : exitTime D γ ≤ (↑(0 : Time) : ℝ≥0∞) := by simpa using h
    obtain ⟨s, hs, hOut⟩ := (exitTime_le_iff_exists hD γ 0).mp h'
    exact hOut ((le_antisymm hs bot_le).symm ▸ hstart)
  have hτ : 0 < (τ : ℝ) := by
    have hp : 0 < τ := by
      change 0 < (exitTime D γ).toNNReal
      exact ENNReal.coe_pos.mp (by rwa [ENNReal.coe_toNNReal hFin])
    exact hp
  have hgγ : Continuous (fun s : ℝ => g (γ (Real.toNNReal s))) :=
    (hg.comp γ.continuous).comp continuous_real_toNNReal
  have hInt : (∫ _ in (0 : ℝ)..(τ : ℝ), ε) ≤ exitOccupation D g γ := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hτ.le (intervalIntegrable_const)
      (hgγ.intervalIntegrable _ _)
    intro s hs
    apply hDg
    by_contra hOut
    have hs' : (Real.toNNReal s : ℝ≥0∞) < exitTime D γ := by
      rw [← ENNReal.coe_toNNReal hFin, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ hs.1.le]
      exact hs.2
    exact hs'.not_ge ((exitTime_le_iff_exists hD γ (Real.toNNReal s)).mpr
      ⟨_, le_rfl, hOut⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hInt
  exact (mul_pos hτ hε).trans_le hInt

private theorem laplacian_not_pos_of_smallBall_exit_mean (hn : 0 < n)
    {v : Ambient n → ℝ} (hv : ContDiff ℝ 3 v) (hc : HasCompactSupport v)
    (p : Ambient n) {R : ℝ} (hR : 0 < R)
    (hmean : ∀ r, 0 < r → r < R →
      (∫ γ, v (exitPoint (ball p r) γ) ∂euclideanWiener n p) = v p) :
    ¬ 0 < (Δ v) p := by
  intro hΔp
  let g := fun x => (Δ v) x / 2
  let δ := (Δ v) p / 4
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hg : Continuous g := (continuous_laplacian_of_contDiff (hv.of_le (by decide))).div_const 2
  have hδg : δ < g p := by
    dsimp [δ, g]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) p hδg
  let r := min (R / 2) ε
  have hr : 0 < r := lt_min (by positivity) hε
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  have hsg (x : Ambient n) (hx : x ∈ ball p r) : δ ≤ g x :=
    (hball (ball_subset_ball (min_le_right _ _) hx)).le
  let μ := euclideanWiener n p
  have hFin : ∀ᵐ γ ∂μ, exitTime (ball p r) γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit hn p isBounded_ball
  obtain ⟨F, hF⟩ := hv.continuous.bounded_above_of_compact_support hc
  have hΔ := continuous_laplacian_of_contDiff (hv.of_le (by decide))
  obtain ⟨G, hG⟩ := hΔ.bounded_above_of_compact_support (hasCompactSupport_laplacian hc)
  have hG' (x : Ambient n) : |g x| ≤ G / 2 := by
    change |(Δ v) x / 2| ≤ _
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hG x) (by norm_num)
  obtain ⟨K, hK, hStep⟩ := gaussianGenerator_estimate_compactSupport hv hc
  obtain ⟨hi, heq⟩ := dynkin_exit_of_stepEstimate_nonneg p isOpen_ball hFin hv.continuous hg
    (fun x => by simpa only [Real.norm_eq_abs] using hF x)
    hG'
    hK hStep (fun x hx => hδ.le.trans (hsg x hx))
  have hpos : ∀ᵐ γ ∂μ, 0 < exitOccupation (ball p r) g γ := by
    filter_upwards [hFin, euclideanWiener_ae_start p] with γ hγ hstart
    exact exitOccupation_pos_of_pos isOpen_ball hg hδ hsg γ
      (hstart.symm ▸ mem_ball_self hr) hγ
  have hsupport : Function.support (exitOccupation (ball p r) g) =ᵐ[μ] univ := by
    filter_upwards [hpos] with γ hγ
    simpa only [mem_univ, iff_true, Function.mem_support] using hγ.ne'
  have hi_pos : 0 < ∫ γ, exitOccupation (ball p r) g γ ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hi).mpr
    rw [measure_congr hsupport, measure_univ]
    exact zero_lt_one
  have hzero : (∫ γ, exitOccupation (ball p r) g γ ∂μ) = 0 := by
    rw [← heq, hmean r hr hrR, sub_self]
  exact hi_pos.ne' hzero

private theorem laplacian_eq_zero_of_smallBall_exit_mean (hn : 0 < n)
    {v : Ambient n → ℝ} (hv : ContDiff ℝ 3 v) (hc : HasCompactSupport v)
    (p : Ambient n) {R : ℝ} (hR : 0 < R)
    (hmean : ∀ r, 0 < r → r < R →
      (∫ γ, v (exitPoint (ball p r) γ) ∂euclideanWiener n p) = v p) :
    (Δ v) p = 0 := by
  apply le_antisymm (le_of_not_gt (laplacian_not_pos_of_smallBall_exit_mean hn hv hc p hR hmean))
  have hneg := laplacian_not_pos_of_smallBall_exit_mean hn hv.neg hc.neg p hR
    (fun r hr hrR => by simp only [integral_neg, hmean r hr hrR])
  change ¬ 0 < (Δ (-v)) p at hneg
  simpa only [InnerProductSpace.laplacian_neg, Pi.neg_apply, neg_pos, not_lt] using hneg

/-- The Borel Dirichlet extension is classically harmonic at every point of
the open domain where Brownian exits almost surely in finite time. -/
theorem harmonicOnNhd_exitPotential (hn : 0 < n) {D : Set (Ambient n)}
    (hD : IsOpen D) (hFin : ∀ x ∈ D, ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤)
    {f : Ambient n → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) :
    InnerProductSpace.HarmonicOnNhd (exitPotential D f) D := by
  let u := exitPotential D f
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0)
  have hLap (p : Ambient n) (hp : p ∈ D) : (Δ u) p = 0 := by
    obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp hD p hp
    let b : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
    let w := smoothExitApproximation D f (R / 2)
    let v := (b : Ambient n → ℝ) * w
    have hR2 : 0 < R / 2 := by positivity
    have hR4 : 0 < R / 4 := by positivity
    have hv : ContDiff ℝ 3 v := b.contDiff.mul
      ((smoothExitApproximation_contDiff hD hf hM₀ hM hR2).of_le (by simp))
    have hcv : HasCompactSupport v := b.hasCompactSupport.mul_right
    have hEq : EqOn v u (closedBall p (R / 4)) := by
      intro q hq
      have hb : b q = 1 := b.one_of_mem_closedBall hq
      change b q * w q = u q
      rw [hb, one_mul]
      refine smoothExitApproximation_eq hn hD hFin hf hM₀ hM q hR2 (fun y hy => hB ?_)
      have h := dist_triangle y q p
      rw [mem_closedBall] at hq
      rw [mem_ball] at hy ⊢
      linarith
    have hEqv : v =ᶠ[𝓝 p] u := (show ∀ᶠ x in 𝓝 p, x ∈ closedBall p (R/4) from closedBall_mem_nhds p hR4).mono hEq
    rw [← (InnerProductSpace.laplacian_congr_nhds hEqv).eq_of_nhds]
    apply laplacian_eq_zero_of_smallBall_exit_mean hn hv hcv p hR4
    intro r hr hrR
    have hrD : ball p r ⊆ D := (ball_subset_ball (by linarith)).trans hB
    have hmean := exitPotential_ball_exit_mean hn hD hFin hf hM p hr hrD
    change (∫ γ, u (exitPoint (ball p r) γ) ∂euclideanWiener n p) = u p at hmean
    rw [hEq (mem_closedBall_self hR4.le), ← hmean]
    apply integral_congr_ae
    filter_upwards [euclideanWiener_ae_finiteExit hn p isBounded_ball,
      euclideanWiener_ae_start p] with γ hγ hstart
    have hstart' : γ 0 ∈ ball p r := by rw [hstart]; exact mem_ball_self hr
    have hx := exitPoint_mem_frontier isOpen_ball hstart' hγ
    rw [frontier_ball p hr.ne'] at hx
    exact hEq (closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hx))
  intro p hp
  exact ⟨(contDiffWithinAt_iff_contDiffAt (hD.mem_nhds hp)).mp
    (((contDiffOn_exitPotential hn hD hFin hf hM).of_le (by simp)) p hp),
    (show ∀ᶠ x in 𝓝 p, x ∈ D from hD.mem_nhds hp).mono (fun x hx => hLap x hx)⟩

private theorem harmonicOnNhd_coordinate (i : Fin n) (D : Set (Ambient n)) :
    InnerProductSpace.HarmonicOnNhd (fun x : Ambient n => x.ofLp i) D := by
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have hl (x : Ambient n) : (Δ (L : Ambient n → ℝ)) x = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    have hL : fderiv ℝ (L : Ambient n → ℝ) = fun _ => L := funext fun _ => L.fderiv
    simp [iteratedFDeriv_two_apply, hL]
  intro x _
  exact ⟨L.contDiff.contDiffAt, Eventually.of_forall hl⟩

private theorem coordinate_frontier_lower {D : Set (Ambient n)} (i : Fin n)
    {a : ℝ} (hLower : ∀ x ∈ D, a ≤ x.ofLp i) {x : Ambient n} (hx : x ∈ frontier D) :
    a ≤ x.ofLp i :=
  (closure_minimal (show D ⊆ {y : Ambient n | a ≤ y.ofLp i} from fun y hy => hLower y hy)
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)))
    (frontier_subset_closure hx)

private theorem ae_exit_frontier {D : Set (Ambient n)} (hD : IsOpen D) {p : Ambient n}
    (hp : p ∈ D) : ∀ᵐ y ∂harmonicMeasure D p, y ∈ frontier D := by
  rw [ae_iff]
  exact harmonicMeasure_frontier_compl hD hp

/-- The coordinate minus its expected Brownian exit coordinate is harmonic
when the domain has a lower coordinate bound and its frontier has an upper
coordinate bound. It suffices that the boundary data are bounded on the true
support of the exit measure. -/
theorem harmonicOnNhd_coordinate_sub_exitPotential {D : Set (Ambient n)}
    (hD : IsOpen D) (i : Fin n) {a b : ℝ}
    (hLower : ∀ x ∈ D, a ≤ x.ofLp i)
    (hUpper : ∀ x ∈ frontier D, x.ofLp i ≤ b) :
    InnerProductSpace.HarmonicOnNhd (fun x =>
      x.ofLp i - exitPotential D (fun y : Ambient n => y.ofLp i) x) D := by
  have hn : 0 < n := i.isLt.bot_lt
  let h (x : Ambient n) := x.ofLp i
  let f := (frontier D).indicator h
  have hc : Measurable h := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable
  have hf : Measurable f := hc.indicator isClosed_frontier.measurableSet
  let M := max |a| |b|
  have hM (x : Ambient n) : ‖f x‖ ≤ M := by
    change ‖(frontier D).indicator h x‖ ≤ M
    by_cases hx : x ∈ frontier D
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le a).trans (coordinate_frontier_lower i hLower hx)),
        (hUpper x hx).trans ((le_abs_self b).trans (le_max_right _ _))⟩
    · rw [indicator_of_notMem hx, norm_zero]
      exact (abs_nonneg a).trans (le_max_left _ _)
  have hFin (x : Ambient n) : ∀ᵐ γ ∂euclideanWiener n x, exitTime D γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit_of_lower_coordinate_bound x i hLower
  have hH := harmonicOnNhd_exitPotential hn hD (fun x _ => hFin x) hf hM
  have heq (x : Ambient n) (hx : x ∈ D) : exitPotential D f x = exitPotential D h x :=
    integral_congr_ae ((ae_exit_frontier hD hx).mono fun y hy => indicator_of_mem hy _)
  have hH' : InnerProductSpace.HarmonicOnNhd (exitPotential D h) D := by
    intro x hx
    exact (InnerProductSpace.harmonicAt_congr_nhds
      ((show ∀ᶠ y in 𝓝 x, y ∈ D from hD.mem_nhds hx).mono heq)).mp (hH x hx)
  exact (harmonicOnNhd_coordinate i D).sub hH'

private theorem last_frontier_nonpos_of_upperHalfSpace_subset {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hOut : ∀ x : Ambient (n + 1), 0 < x.ofLp (Fin.last n) → x ∈ D)
    {y : Ambient (n + 1)} (hy : y ∈ frontier D) : y.ofLp (Fin.last n) ≤ 0 := by
  rw [frontier, hD.interior_eq] at hy
  exact le_of_not_gt (fun h => hy.2 (hOut y h))

/-- The planar height minus the expected exit height is a classical harmonic
function on every open outward half-space perturbation with a lower slab
bound. The exit time is finite by the existing coordinate hitting theorem. -/
theorem harmonicOnNhd_outward_height_potential {D : Set (Ambient (n + 1))}
    (hD : IsOpen D)
    (hOut : ∀ x : Ambient (n + 1), 0 < x.ofLp (Fin.last n) → x ∈ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ x.ofLp (Fin.last n)) :
    InnerProductSpace.HarmonicOnNhd (fun p =>
      p.ofLp (Fin.last n) - exitPotential D (fun y => y.ofLp (Fin.last n)) p) D :=
  harmonicOnNhd_coordinate_sub_exitPotential hD (Fin.last n) hLower
    (fun _ hy => last_frontier_nonpos_of_upperHalfSpace_subset hD hOut hy)

/-- On an outward half-space perturbation with depth bound `H`, the
height-normalized potential lies between the height and the height plus `H`. -/
theorem outward_height_potential_bounds {D : Set (Ambient (n + 1))}
    (hD : IsOpen D)
    (hOut : ∀ x : Ambient (n + 1), 0 < x.ofLp (Fin.last n) → x ∈ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ x.ofLp (Fin.last n))
    {p : Ambient (n + 1)} (hp : p ∈ D) :
    p.ofLp (Fin.last n) ≤
      p.ofLp (Fin.last n) - exitPotential D (fun y => y.ofLp (Fin.last n)) p ∧
    p.ofLp (Fin.last n) - exitPotential D (fun y => y.ofLp (Fin.last n)) p ≤
      p.ofLp (Fin.last n) + H := by
  let i := Fin.last n
  let μ := harmonicMeasure D p
  let h (x : Ambient (n + 1)) := x.ofLp i
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _
    (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound p i hLower)
  have hs : ∀ᵐ y ∂μ, -H ≤ h y ∧ h y ≤ 0 := (ae_exit_frontier hD hp).mono
    fun _ hy => ⟨coordinate_frontier_lower i hLower hy,
      last_frontier_nonpos_of_upperHalfSpace_subset hD hOut hy⟩
  have hi : Integrable h μ := by
    apply (integrable_const |H|).mono'
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.aestronglyMeasurable
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_abs_self H)).trans hx.1, hx.2.trans (abs_nonneg H)⟩
  have hlo : -H ≤ ∫ x, h x ∂μ := by
    simpa [integral_const] using integral_mono_ae (integrable_const (-H)) hi
      (hs.mono fun _ hy => hy.1)
  have hhi : (∫ x, h x ∂μ) ≤ 0 := integral_nonpos_of_ae (hs.mono fun _ hy => hy.2)
  change h p ≤ h p - (∫ x, h x ∂μ) ∧ h p - (∫ x, h x ∂μ) ≤ h p + H
  constructor <;> linarith

end

end Harmonic
