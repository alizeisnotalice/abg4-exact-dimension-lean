module

public import Harmonic.PlanarLayers
public import Harmonic.PlanarFluxGeometry
public import Harmonic.SignedOccupation
public import Harmonic.DynkinGenerator
public import Harmonic.KilledDynkin
public import Harmonic.VerticalTest
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The distributional flux of planar Brownian entrance

Lebesgue measure on a horizontal entrance plane is transported to first exit.
The killed occupation bound and its symmetry make the compact-test calculation
integrable even when the exit measure has infinite total mass.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Laplacian Topology

@[expose] public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

private theorem integrable_compact_of_density {ρ φ : Ambient n → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable φ (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  rw [integrable_withDensity_iff_integrable_smul' hρ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul, Pi.mul_def] using
    (hρ.mul hφ).integrable_of_hasCompactSupport hφc.mul_left

private theorem integral_compact_of_density {ρ φ : Ambient n → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) :
    (∫ x, φ x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      ∫ x, ρ x * φ x := by
  rw [integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]

private theorem finiteOnCompacts_bind_of_smooth_exit_integrable
    {μ : Measure (Ambient n)} {κ : Kernel (Ambient n) (Ambient n)} [IsMarkovKernel κ]
    (hInt : ∀ {φ : Ambient n → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      Integrable (fun x ↦ ∫ z, φ z ∂κ x) μ) :
    IsFiniteMeasureOnCompacts (μ.bind κ) := by
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Ambient n)
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  let χ : ContDiffBump (0 : Ambient n) := ⟨r, r + 1, hr, by linarith⟩
  have hKχ (x : Ambient n) (hx : x ∈ K) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hx))
  have hχ : ContDiff ℝ 3 χ := χ.contDiff
  have hχc : HasCompactSupport χ := χ.hasCompactSupport
  have hχInt (x : Ambient n) : Integrable (χ : Ambient n → ℝ) (κ x) :=
    χ.continuous.integrable_of_hasCompactSupport hχc
  have hν : (∫⁻ z, ENNReal.ofReal (χ z) ∂μ.bind κ) < ⊤ := by
    rw [Measure.lintegral_bind κ.aemeasurable χ.continuous.measurable.ennreal_ofReal.aemeasurable]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hχInt _) (ae_of_all _ χ.nonneg')]
    exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt (hInt hχ hχc).2)
  calc
    μ.bind κ K = ∫⁻ z, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ.bind κ := by
      rw [lintegral_indicator hK.measurableSet, lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (χ z) ∂μ.bind κ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ K
      · simp [hz, hKχ _ hz]
      · simp [hz]
    _ < ⊤ := hν

private theorem integral_flux_of_occupation
    {ν : Measure (Ambient n)} {φ ρ g mass U affine : Ambient n → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (haffine : Continuous affine)
    (hmass : Integrable (fun z ↦ ((Δ φ) z / 2) * mass z))
    (hDynkin : (∫ z, φ z ∂ν) =
      (∫ z, ρ z * φ z) + ∫ z, ((Δ φ) z / 2) * mass z)
    (hIBP : (∫ z, ρ z * φ z) = ∫ z, (Δ φ) z * g z)
    (hAffine : (∫ z, (Δ φ) z * affine z) = 0)
    (hIdentity : ∀ z, g z + mass z / 2 = U z + affine z) :
    (∫ z, φ z ∂ν) = ∫ z, (Δ φ) z * U z := by
  have hΔ : Continuous (Δ φ) := continuous_laplacian_of_contDiff (hφ.of_le (by norm_num))
  have hΔc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hGInt : Integrable (fun z ↦ (Δ φ) z * g z) :=
    (hΔ.mul hg).integrable_of_hasCompactSupport hΔc.mul_right
  have hAInt : Integrable (fun z ↦ (Δ φ) z * affine z) :=
    (hΔ.mul haffine).integrable_of_hasCompactSupport hΔc.mul_right
  have hU : ∀ z, (Δ φ) z * U z =
      ((Δ φ) z * g z + ((Δ φ) z / 2) * mass z) - (Δ φ) z * affine z := by
    intro z
    linarith [congrArg (fun r : ℝ ↦ (Δ φ) z * r) (hIdentity z)]
  rw [hDynkin, hIBP, ← integral_add hGInt hmass]
  have hUSub : (fun z ↦ (Δ φ) z * U z) =
      (fun z ↦ ((Δ φ) z * g z + ((Δ φ) z / 2) * mass z) - (Δ φ) z * affine z) :=
    funext hU
  rw [hUSub]
  have hSub := integral_sub (hGInt.add hmass) hAInt
  simp only [Pi.add_apply, hAffine, sub_zero] at hSub
  exact hSub.symm

private theorem integrate_exit_formula
    {κ : Kernel (Ambient n) (Ambient n)} [IsMarkovKernel κ]
    {ρ φ occupation : Ambient n → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hOccupation : Integrable occupation (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    (hDynkin : ∀ᵐ x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)),
      (∫ z, φ z ∂κ x) = φ x + occupation x) :
    Integrable (fun x ↦ ∫ z, φ z ∂κ x)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ∧
    (∫ x, (∫ z, φ z ∂κ x) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      (∫ x, ρ x * φ x) +
        ∫ x, occupation x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hInt := integrable_compact_of_density hρ hρ₀ hφ hφc
  have ha : (fun x ↦ ∫ z, φ z ∂κ x) =ᵐ[volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))]
      φ + occupation := hDynkin
  refine ⟨(hInt.add hOccupation).congr ha.symm, ?_⟩
  rw [integral_congr_ae hDynkin, integral_add hInt hOccupation,
    integral_compact_of_density hρ.measurable hρ₀]

set_option maxHeartbeats 600000 in
private theorem flux_from_exit_and_occupation
    {κ : Kernel (Ambient n) (Ambient n)} [IsMarkovKernel κ]
    {ν : Measure (Ambient n)} {ρ g mass U affine : Ambient n → ℝ}
    {occupation : (Ambient n → ℝ) → Ambient n → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hg : Continuous g) (haffine : Continuous affine)
    (hbind : ν = (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).bind κ)
    (hOcc : ∀ {F : Ambient n → ℝ}, Continuous F → HasCompactSupport F →
      Integrable (occupation F) (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ∧
        Integrable (fun z ↦ F z * mass z) ∧
        (∫ z, occupation F z ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
          ∫ z, F z * mass z)
    (hDynkin : ∀ {φ : Ambient n → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      ∀ᵐ x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)),
        (∫ z, φ z ∂κ x) = φ x + occupation (fun y ↦ (Δ φ) y / 2) x)
    (hIBP : ∀ {φ : Ambient n → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ z, ρ z * φ z) = ∫ z, (Δ φ) z * g z)
    (hAffine : ∀ {φ : Ambient n → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ z, (Δ φ) z * affine z) = 0)
    (hIdentity : ∀ z, g z + mass z / 2 = U z + affine z) :
    IsFiniteMeasureOnCompacts ν ∧
      ∀ {φ : Ambient n → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
        (∫ z, φ z ∂ν) = ∫ z, (Δ φ) z * U z := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hΔ (φ : Ambient n → ℝ) (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
      Continuous (fun y ↦ (Δ φ) y / 2) ∧ HasCompactSupport (fun y ↦ (Δ φ) y / 2) := by
    refine ⟨(continuous_laplacian_of_contDiff (hφ.of_le (by norm_num))).div_const _, ?_⟩
    apply (hasCompactSupport_laplacian hφc).comp_left (g := fun a : ℝ ↦ a / 2)
    simp
  have hExpected (φ : Ambient n → ℝ) (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :=
    integrate_exit_formula hρ hρ₀ hφ.continuous hφc
      (hOcc (hΔ φ hφ hφc).1 (hΔ φ hφ hφc).2).1 (hDynkin hφ hφc)
  have hLocal : IsFiniteMeasureOnCompacts ν := by
    rw [hbind]
    exact finiteOnCompacts_bind_of_smooth_exit_integrable fun hφ hφc ↦ (hExpected _ hφ hφc).1
  let _ := hLocal
  refine ⟨hLocal, fun {φ} hφ hφc ↦ ?_⟩
  have hInt : Integrable φ ν := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hκInt : Integrable φ (κ ∘ₘ μ) := by
    rw [← hbind]
    exact hInt
  have hκEq : (∫ z, φ z ∂ν) = ∫ x, (∫ z, φ z ∂κ x) ∂μ := by
    rw [hbind, Measure.comp_eq_comp_const_apply]
    rw [Measure.comp_eq_comp_const_apply] at hκInt
    simpa only [Kernel.const_apply] using
      Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ()) (f := φ) hκInt
  obtain ⟨_, hm, hSym⟩ := hOcc (hΔ φ hφ hφc).1 (hΔ φ hφ hφc).2
  have hDy : (∫ z, φ z ∂ν) = (∫ z, ρ z * φ z) + ∫ z, ((Δ φ) z / 2) * mass z := by
    rw [hκEq, (hExpected φ hφ hφc).2, hSym]
  exact integral_flux_of_occupation hφ hφc hg haffine hm hDy (hIBP hφ hφc)
    (hAffine hφ hφc) hIdentity

private theorem killedOccupation_congr_of_eqOn {D : Set (Ambient n)} (hD : IsOpen D)
    {f g : Ambient n → ℝ≥0∞} (hfg : EqOn f g D) (z : Ambient n) :
    killedOccupation D f z = killedOccupation D g z := by
  unfold killedOccupation
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro r
  by_cases ht : (r.toNNReal : ℝ≥0∞) < exitTime D w
  · have hStay := ((lt_exitTime_iff_forall hD w r.toNNReal).mp ht) _ le_rfl
    simp [killedPayoff, ht, hfg hStay]
  · simp [killedPayoff, ht]

private theorem killedOccupation_eq_zero_of_notMem {D : Set (Ambient n)} (hD : IsOpen D)
    {z : Ambient n} (hz : z ∉ D) (f : Ambient n → ℝ≥0∞) :
    killedOccupation D f z = 0 := by
  unfold killedOccupation
  calc
    _ = ∫⁻ _ : Path (Ambient n), 0 ∂euclideanWiener n z := by
      apply lintegral_congr_ae
      filter_upwards [euclideanWiener_ae_start z] with w hw
      have hNo (r : ℝ) : ¬ (r.toNNReal : ℝ≥0∞) < exitTime D w := by
        intro ht
        exact hz (hw ▸ (lt_exitTime_iff_forall hD w r.toNNReal).mp ht 0 zero_le)
      simp [killedPayoff, hNo]
    _ = _ := lintegral_zero

private theorem killedOccupation_const_mul {D : Set (Ambient n)} (hD : IsOpen D)
    (c : ℝ≥0∞) {f : Ambient n → ℝ≥0∞} (hf : Measurable f) (z : Ambient n) :
    killedOccupation D (fun y ↦ c * f y) z = c * killedOccupation D f z := by
  have hStep (t : Time) : killedTransition D t (fun y ↦ c * f y) z =
      c * killedTransition D t f z := by
    have hm : Measurable (killedPayoff D f t) :=
      (measurable_killedPayoff hD hf).comp (measurable_const.prodMk measurable_id)
    unfold killedTransition
    rw [← lintegral_const_mul c hm]
    apply lintegral_congr
    intro w
    by_cases ht : (t : ℝ≥0∞) < exitTime D w <;> simp [killedPayoff, ht]
  have hm : Measurable (fun r : ℝ ↦ killedTransition D r.toNNReal f z) :=
    (measurable_killedTransition hD hf).comp (measurable_real_toNNReal.prodMk measurable_const)
  rw [killedOccupation_eq_lintegral_transition hD (hf.const_mul c),
    killedOccupation_eq_lintegral_transition hD hf, ← lintegral_const_mul c hm]
  exact lintegral_congr fun r ↦ hStep r.toNNReal

set_option maxHeartbeats 1000000 in
/-- Occupation against the normalized vertical density and its stopped potential. -/
theorem entrance_density_occupation {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z) :
    let ρ := fun z : Ambient (n + 1) ↦ entranceDensity (planarHeight z)
    let mass := killedOccupation D (fun z ↦ ENNReal.ofReal (ρ z))
    (∃ C : ℝ≥0, ∀ z, mass z ≤ C) ∧
      ∀ z, entrancePotential (planarHeight z) + (mass z).toReal / 2 =
        (1 / 2 : ℝ) - meanExitHeight D z := by
  let f : Ambient (n + 1) → ℝ := fun z ↦ boundedEntrancePotential H (planarHeight z)
  let g : Ambient (n + 1) → ℝ := fun z ↦ (Δ f) z / 2
  let ρ : Ambient (n + 1) → ℝ := fun z ↦ entranceDensity (planarHeight z)
  let mass := killedOccupation D (fun z ↦ ENNReal.ofReal (ρ z))
  have hf : ContDiff ℝ 3 f := boundedEntrancePotential_last_contDiff n H
  have hg : Continuous g := (continuous_laplacian_of_contDiff (hf.of_le (by norm_num))).div_const _
  obtain ⟨R, hR₀, hR⟩ := boundedEntrancePotential_last_bounds n H
  obtain ⟨G, _, hG⟩ := boundedEntrancePotential_last_laplacian_bound n H
  have hR' (z : Ambient (n + 1)) : |f z| ≤ R := (hR z).1
  have hGen (z : Ambient (n + 1)) (hz : z ∈ D) : (Δ f) z = ρ z :=
    laplacian_boundedEntrancePotential_last H z (hLower z hz)
  have hScale (z : Ambient (n + 1)) :
      mass z = (2 : ℝ≥0∞) * killedOccupation D (fun y ↦ ENNReal.ofReal (g y)) z := by
    change killedOccupation D (fun y ↦ ENNReal.ofReal (ρ y)) z = _
    rw [← killedOccupation_const_mul hD 2 hg.measurable.ennreal_ofReal z]
    apply killedOccupation_congr_of_eqOn hD
    intro y hy
    have hEq : ρ y = 2 * g y := by dsimp only [g]; rw [hGen y hy]; ring
    change ENNReal.ofReal (ρ y) = (2 : ℝ≥0∞) * ENNReal.ofReal (g y)
    rw [hEq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hAll (z : Ambient (n + 1)) : mass z ≤ ENNReal.ofReal (4 * R) ∧
      entrancePotential (planarHeight z) + (mass z).toReal / 2 =
        (1 / 2 : ℝ) - meanExitHeight D z := by
    by_cases hz : z ∈ D
    · have hFin := planar_ae_finiteExit z hLower
      have hNonneg (y : Ambient (n + 1)) (hy : y ∈ D) : 0 ≤ g y := by
        dsimp only [g]
        rw [hGen y hy]
        exact div_nonneg (entranceDensity_nonneg _) (by norm_num)
      have hBounded : ∀ᵐ w ∂euclideanWiener (n + 1) z, ∀ T : Time,
          |f (w (boundedExitTime D T w))| ≤ R := ae_of_all _ fun w T ↦ hR' _
      have hLim := dynkin_exit_of_boundedExit_nonneg z hD hf.continuous.measurable
        hg.measurable hFin hBounded hNonneg (fun y _ ↦ hG y)
        (fun T ↦ dynkin_boundedExit_laplacian z hD T hf hR' hG hR₀ fun y ↦ (hR y).2)
      have hFinMass : mass z ≠ ⊤ := by
        rw [hScale]
        exact ENNReal.mul_ne_top (by norm_num) hLim.1
      have hReal : (mass z).toReal / 2 = (∫ y, f y ∂harmonicMeasure D z) - f z := by
        rw [hScale, ENNReal.toReal_mul, hLim.2]
        norm_num
      let _ : IsProbabilityMeasure (harmonicMeasure D z) :=
        firstExitLaw_isProbabilityMeasure hD _ hFin
      have hMeanBound : |∫ y, f y ∂harmonicMeasure D z| ≤ R := by
        have h := norm_integral_le_of_norm_le_const
          (μ := harmonicMeasure D z) (f := f) (ae_of_all _ fun y ↦ by
            simpa only [Real.norm_eq_abs] using hR' y)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
      refine ⟨(ENNReal.le_ofReal_iff_toReal_le hFinMass (by positivity)).2
        (by linarith [(abs_le.mp hMeanBound).2, (abs_le.mp (hR' z)).1]), ?_⟩
      have hExit : (∫ y, f y ∂harmonicMeasure D z) = (1 / 2 : ℝ) - meanExitHeight D z := by
        let f₀ : Ambient (n + 1) → ℝ := fun y ↦ entrancePotential (planarHeight y)
        have hf₀ : Measurable f₀ :=
          (entrancePotential_contDiff.continuous.comp continuous_planarHeight).measurable
        calc
          _ = ∫ y, f₀ y ∂harmonicMeasure D z := by
            apply integral_congr_ae
            filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower z] with
              y hy
            have hy' : -H ≤ planarHeight y := by
              simpa only [min_eq_left (hLower z hz)] using hy.1
            exact boundedEntrancePotential_eq H (planarHeight y) hy'
          _ = _ := by
            rw [← integral_exitPoint_eq_harmonicMeasure hD z hFin hf₀]
            exact integral_affine_exitHeight hD hUpper hLower
              entrancePotential_contDiff.continuous.measurable
              (fun _ hy ↦ entrancePotential_of_nonpos hy) z
      rw [hReal, hExit, show f z = entrancePotential (planarHeight z) from
        boundedEntrancePotential_eq H (planarHeight z) (hLower z hz)]
      ring
    · have hz₀ : planarHeight z ≤ 0 := le_of_not_gt fun hpos ↦ hz (hUpper hpos)
      have hm : mass z = 0 := killedOccupation_eq_zero_of_notMem (n := n + 1) hD hz
        (fun y ↦ ENNReal.ofReal (ρ y))
      rw [hm, meanExitHeight_eq_of_notMem hD hz, entrancePotential_of_nonpos hz₀]
      simp
  refine ⟨⟨(4 * R).toNNReal, fun z ↦ ?_⟩, fun z ↦ (hAll z).2⟩
  change mass z ≤ (↑(4 * R).toNNReal : ℝ≥0∞)
  rw [ENNReal.ofNNReal_toNNReal]
  exact (hAll z).1

/-- The normalized entrance potential is height minus the mean exit height. -/
def planarFluxPotential (D : Set (Ambient (n + 1))) (z : Ambient (n + 1)) : ℝ :=
  planarHeight z - meanExitHeight D z

set_option maxHeartbeats 1000000 in
/-- First-exit flux from a horizontal plane is locally finite and is the
distributional Laplacian of height minus the mean exit height. -/
theorem planarEntranceMeasure_distributionalFlux {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z) :
    IsFiniteMeasureOnCompacts (planarEntranceMeasure hD) ∧
      ∀ {φ : Ambient (n + 1) → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
        (∫ z, φ z ∂planarEntranceMeasure hD) = ∫ z, (Δ φ) z * planarFluxPotential D z := by
  let κ := exitKernel hD
  let _ : IsMarkovKernel κ := exitKernel_isMarkov hD hLower
  let ρ : Ambient (n + 1) → ℝ := fun z ↦ entranceDensity (planarHeight z)
  let g : Ambient (n + 1) → ℝ := fun z ↦ entrancePotential (planarHeight z)
  let V : Ambient (n + 1) → ℝ := fun z ↦ (1 / 2 : ℝ) - planarHeight z
  let mass := killedOccupation D (fun y ↦ ENNReal.ofReal (ρ y))
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hρ : Continuous ρ := continuous_entranceDensity.comp continuous_planarHeight
  have hg : Continuous g := entrancePotential_contDiff.continuous.comp continuous_planarHeight
  have hV : Continuous V := continuous_const.sub continuous_planarHeight
  have hSupport (r : ℝ) (hr : r < 0) : ENNReal.ofReal (entranceDensity r) = 0 := by
    rw [entranceDensity_eq_zero_of_not_mem (fun h ↦ hr.not_gt h.1), ENNReal.ofReal_zero]
  have hBind : planarEntranceMeasure hD = μ.bind κ :=
    planarEntranceMeasure_eq_bind_verticalDensity (n := n) (a := -H)
      (ρ := fun r : ℝ ↦ ENNReal.ofReal (entranceDensity r))
      hD hUpper hLower continuous_entranceDensity.measurable.ennreal_ofReal
      hSupport lintegral_entranceDensity
  obtain ⟨hK, hElapsed⟩ := entrance_density_occupation hD hUpper hLower
  have hId (z : Ambient (n + 1)) :
      g z + (mass z).toReal / 2 = planarFluxPotential D z + V z := by
    change entrancePotential (planarHeight z) + (mass z).toReal / 2 = _
    rw [hElapsed z]
    unfold planarFluxPotential V
    ring
  have hOcc : ∀ {F : Ambient (n + 1) → ℝ}, Continuous F → HasCompactSupport F →
      Integrable (killedOccupationReal D F) μ ∧
        Integrable (fun z ↦ F z * (mass z).toReal) ∧
        (∫ z, killedOccupationReal D F z ∂μ) = ∫ z, F z * (mass z).toReal := by
    intro F hF hFc
    have hFi : Integrable F volume := hF.integrable_of_hasCompactSupport hFc
    refine ⟨integrable_killedOccupationReal hD hρ.measurable hF.measurable hFi hK, ?_,
      integral_killedOccupationReal_swap hD hρ.measurable hF.measurable hFi hK⟩
    obtain ⟨C, hC⟩ := hK
    have hm : Measurable mass := measurable_killedOccupation hD hρ.measurable.ennreal_ofReal
    refine hFi.mul_bdd hm.ennreal_toReal.aestronglyMeasurable (c := (C : ℝ)) ?_
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.coe_toReal C]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC z)
  have hDy : ∀ {φ : Ambient (n + 1) → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      ∀ᵐ x ∂μ, (∫ z, φ z ∂κ x) =
        φ x + killedOccupationReal D (fun y ↦ (Δ φ) y / 2) x := by
    intro φ hφ hφc
    let F := fun z ↦ (Δ φ) z / 2
    have hF : Continuous F := (continuous_laplacian_of_contDiff (hφ.of_le (by norm_num))).div_const _
    have hFc : HasCompactSupport F :=
      (hasCompactSupport_laplacian hφc).comp_left (g := fun a : ℝ ↦ a / 2) (by simp)
    have hFi : Integrable F volume := hF.integrable_of_hasCompactSupport hFc
    obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    filter_upwards [ae_killedOccupation_abs_lt_top hD hρ.measurable hF.measurable hFi hK] with z hz
    have hA : ∀ᵐ w ∂euclideanWiener (n + 1) z, ∀ T : Time,
        |φ (w (boundedExitTime D T w))| ≤ B := ae_of_all _ fun w T ↦ by
      simpa only [Real.norm_eq_abs] using hB (w (boundedExitTime D T w))
    have h := dynkin_exit_of_boundedExit z hD hφ.continuous.measurable hF.measurable
      (planar_ae_finiteExit z hLower) hA
      (fun T ↦ dynkin_boundedExit_laplacian_compactSupport z hD T hφ hφc) hz.ne
    have h' : (∫ y, φ y ∂harmonicMeasure D z) - φ z = killedOccupationReal D F z := h
    simpa only [κ, exitKernel_apply] using (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)
  refine flux_from_exit_and_occupation
    (κ := κ) (ν := planarEntranceMeasure hD) (ρ := ρ) (g := g)
    (U := planarFluxPotential D) (mass := fun z ↦ (mass z).toReal)
    (affine := V) (occupation := killedOccupationReal D)
    hρ (fun z ↦ entranceDensity_nonneg _) hg hV hBind hOcc hDy ?_ ?_ hId
  · intro φ hφ hφc
    simpa only [ρ, g, planarHeight, mul_comm (entranceDensity _)] using
      integral_mul_entranceDensity_last (hφ.of_le (by norm_num)) hφc
  · intro φ hφ hφc
    exact integral_laplacian_mul_affine_last_eq_zero (hφ.of_le (by norm_num)) hφc (1 / 2)

/-- The normalized potential is locally integrable, so it defines a distribution. -/
theorem locallyIntegrable_planarFluxPotential {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z) :
    LocallyIntegrable (planarFluxPotential D) volume :=
  locallyIntegrable_planarPotential hD hUpper hLower



end

end Harmonic
