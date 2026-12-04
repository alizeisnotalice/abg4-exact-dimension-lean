module

public import Harmonic.CarlesonExit
public import Harmonic.InteriorHarnack
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Harnack bounds for the harmonic profile

The Brownian exit measures at the ends of a finite interior chain are
ordered up to its explicit Harnack factor. The stopped mean on a bounded
open union of comparison balls transfers this factor to the profile.
A logarithmic chain-length bound supplies the polynomial input to the
boundary Carleson estimate.
-/

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Laplacian

public section

namespace Harmonic

/-- Each step reaches the next center within one radius, with the ball
of twice that radius about the next center contained in the domain. -/
structure InteriorHarnackChain {n : ℕ} (D : Set (Ambient n)) (p q : Ambient n) (m : ℕ) where
  center : ℕ → Ambient n
  radius : ℕ → ℝ
  start_eq : center 0 = p
  end_eq : center m = q
  radius_pos : ∀ j < m, 0 < radius j
  step_le : ∀ j < m, dist (center j) (center (j + 1)) ≤ radius j
  ball_subset : ∀ j < m, ball (center (j + 1)) (2 * radius j) ⊆ D

private theorem integrable_profile_harmonicMeasure {n : ℕ} (hn : 0 < n)
    {U : Set (Ambient n)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) {u : Ambient n → ℝ} (hu : Continuous u) :
    Integrable u (harmonicMeasure U p) := by
  have : IsProbabilityMeasure (harmonicMeasure U p) :=
    harmonicMeasure_isProbabilityMeasure hn p hU hb
  obtain ⟨z, _, hz⟩ := hb.isCompact_closure.exists_isMaxOn
    ⟨p, subset_closure hp⟩ hu.norm.continuousOn
  refine Integrable.of_bound hu.measurable.aestronglyMeasurable ‖u z‖ ?_
  exact (ae_iff.mpr (harmonicMeasure_frontier_compl hU hp)).mono
    fun _ hy ↦ hz (frontier_subset_closure hy)

private theorem harmonicProfile_le_harnackChain_in_window {n : ℕ} (hn : 0 < n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUD : U ⊆ D)
    {u : Ambient n → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (huD : ContDiffOn ℝ 3 u D) (hLap : ∀ x ∈ D, (Δ u) x = 0)
    {p q : Ambient n} {m : ℕ} (hp : p ∈ U) (hq : q ∈ U)
    (chain : InteriorHarnackChain U p q m) :
    u p ≤ ((2 : ℝ) ^ n) ^ m * u q := by
  let c : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n) ^ m
  have hc : c ≠ ⊤ := by dsimp [c]; finiteness
  have hμ : harmonicMeasure U p ≤ c • harmonicMeasure U q := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [smul_apply, smul_eq_mul]
    simpa only [chain.start_eq, chain.end_eq, c] using
      harmonicMeasure_le_harnack_chain hn hU hS
        (fun x _ ↦ euclideanWiener_ae_finiteExit hn x hUb)
        chain.center chain.radius m chain.radius_pos chain.step_le chain.ball_subset
  have hInt := integrable_profile_harmonicMeasure hn hU hUb hq hu
  have hCompare := integral_mono_measure hμ (Eventually.of_forall hu0) (hInt.smul_measure hc)
  rw [integral_smul_measure, smul_eq_mul] at hCompare
  calc
    u p = ∫ x, u x ∂harmonicMeasure U p :=
      integral_harmonicMeasure_eq_of_laplacian_zero_on hn hD hDc hU hUb hUD hp hu hu0 huD hLap
    _ ≤ c.toReal * (∫ x, u x ∂harmonicMeasure U q) := hCompare
    _ = _ := by
      rw [← integral_harmonicMeasure_eq_of_laplacian_zero_on hn hD hDc hU hUb hUD hq hu hu0 huD hLap]
      simp [c, ENNReal.toReal_pow]

/-- The profile satisfies Harnack comparison along any finite interior
chain of the indicated balls. The union of those balls supplies the
bounded comparison window. -/
theorem harmonicProfile_le_harnackChain {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    {u : Ambient n → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (huD : ContDiffOn ℝ 3 u D) (hLap : ∀ x ∈ D, (Δ u) x = 0)
    {p q : Ambient n} {m : ℕ} (chain : InteriorHarnackChain D p q m) :
    u p ≤ ((2 : ℝ) ^ n) ^ m * u q := by
  by_cases hm : m = 0
  · subst m
    have hpq : p = q := chain.start_eq.symm.trans chain.end_eq
    simp [hpq]
  let balls (j : Fin m) := ball (chain.center ((j : ℕ) + 1)) (2 * chain.radius j)
  let U := ⋃ j : Fin m, balls j
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_ball
  have hUb : Bornology.IsBounded U := Bornology.isBounded_iUnion.mpr fun _ ↦ isBounded_ball
  have hUD : U ⊆ D := iUnion_subset fun j ↦ chain.ball_subset j j.isLt
  have hp : p ∈ U := by
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    refine mem_iUnion.mpr ⟨j, mem_ball.mpr ?_⟩
    have h := chain.step_le 0 j.isLt
    have hr := chain.radius_pos 0 j.isLt
    rw [chain.start_eq] at h
    change dist p (chain.center 1) < 2 * chain.radius 0
    linarith
  have hq : q ∈ U := by
    obtain ⟨j, h⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hj : j < m := by omega
    refine mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
    change q ∈ ball (chain.center (j + 1)) (2 * chain.radius j)
    rw [show j + 1 = m from h.symm, chain.end_eq]
    exact mem_ball_self (by linarith [chain.radius_pos j hj])
  exact harmonicProfile_le_harnackChain_in_window hn hD hDc hU hUb hUD hu hu0 huD hLap hp hq
    { chain with
      ball_subset := fun j hj ↦ subset_iUnion balls ⟨j, hj⟩ }

/-- Turning a logarithmic step count into the corresponding polynomial
Harnack factor. The logarithm is natural. -/
theorem harnackChainFactor_le_rpow_of_length {n m : ℕ} {t m₀ m₁ : ℝ}
    (ht : 0 < t) (hm : (m : ℝ) ≤ m₀ + m₁ * Real.log t) :
    ((2 : ℝ) ^ n) ^ m ≤ (2 : ℝ) ^ ((n : ℝ) * m₀) *
      t ^ (m₁ * (n : ℝ) * Real.log 2) := by
  have hTwo : (0 : ℝ) < 2 := by norm_num
  calc
    ((2 : ℝ) ^ n) ^ m = (2 : ℝ) ^ ((n : ℝ) * (m : ℝ)) := by
      rw [Real.rpow_mul hTwo.le, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (m₀ + m₁ * Real.log t)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = _ := by
      rw [mul_add, Real.rpow_add hTwo]
      congr 1
      rw [Real.rpow_def_of_pos hTwo, Real.rpow_def_of_pos ht]
      congr 1
      ring

/-- The profile estimate from an interior chain of logarithmically many
steps at relative scale t. -/
theorem harmonicProfile_le_polynomial_of_harnackChain {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    {u : Ambient n → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (huD : ContDiffOn ℝ 3 u D) (hLap : ∀ x ∈ D, (Δ u) x = 0)
    {p q : Ambient n} {m : ℕ} (chain : InteriorHarnackChain D p q m)
    {t m₀ m₁ : ℝ} (ht : 0 < t) (hm : (m : ℝ) ≤ m₀ + m₁ * Real.log t) :
    u p ≤ ((2 : ℝ) ^ ((n : ℝ) * m₀) * u q) *
      t ^ (m₁ * (n : ℝ) * Real.log 2) := by
  calc
    u p ≤ ((2 : ℝ) ^ n) ^ m * u q := harmonicProfile_le_harnackChain hn hD hDc hu hu0 huD hLap chain
    _ ≤ ((2 : ℝ) ^ ((n : ℝ) * m₀) * t ^ (m₁ * (n : ℝ) * Real.log 2)) * u q :=
      mul_le_mul_of_nonneg_right (harnackChainFactor_le_rpow_of_length (n := n) ht hm) (hu0 q)
    _ = _ := by ring

/-- The ceiling of the base-two logarithm is the first dyadic level at
which the scale reaches t. -/
theorem ceil_logb_two_le_iff {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ⌈Real.logb 2 t⌉₊ ≤ k ↔ t ≤ (2 : ℝ) ^ k := by
  rw [Nat.ceil_le, ← Real.rpow_natCast, Real.logb_le_iff_le_rpow (by norm_num) ht]

/-- A fixed number of steps per dyadic level gives a polynomial whose
exponent is the ambient dimension times the number of steps per level. -/
theorem harnackChainFactor_le_of_dyadic_length {n m m₀ m₁ : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hm : m ≤ m₀ + m₁ * ⌈Real.logb 2 t⌉₊) :
    ((2 : ℝ) ^ n) ^ m ≤ (2 : ℝ) ^ (n * (m₀ + m₁)) * t ^ (n * m₁) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCeil : (⌈Real.logb 2 t⌉₊ : ℝ) ≤ Real.logb 2 t + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) ht)).le
  have hLen : (m : ℝ) ≤ ((m₀ + m₁ : ℕ) : ℝ) + ((m₁ : ℝ) / Real.log 2) * Real.log t := by
    calc
      (m : ℝ) ≤ (m₀ : ℝ) + (m₁ : ℝ) * (⌈Real.logb 2 t⌉₊ : ℝ) := by exact_mod_cast hm
      _ ≤ (m₀ : ℝ) + (m₁ : ℝ) * (Real.logb 2 t + 1) :=
        add_le_add (le_refl (m₀ : ℝ)) (mul_le_mul_of_nonneg_left hCeil (Nat.cast_nonneg m₁))
      _ = _ := by rw [Real.logb, Nat.cast_add]; ring
  have hA : (m₁ : ℝ) / Real.log 2 * (n : ℝ) * Real.log 2 = (↑(n * m₁) : ℝ) := by
    push_cast
    field_simp [hlog.ne']
  simpa only [hA, ← Nat.cast_mul, Real.rpow_natCast] using
    harnackChainFactor_le_rpow_of_length (n := n) (zero_lt_one.trans_le ht) hLen

/-- Interior Harnack along a dyadic ladder with at most m₁ comparison
steps per level and at most m₀ further steps. -/
theorem harmonicProfile_le_polynomial_of_dyadic_harnackChain {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    {u : Ambient n → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (huD : ContDiffOn ℝ 3 u D) (hLap : ∀ x ∈ D, (Δ u) x = 0)
    {p q : Ambient n} {m : ℕ} (chain : InteriorHarnackChain D p q m)
    {t : ℝ} {m₀ m₁ : ℕ} (ht : 1 ≤ t)
    (hm : m ≤ m₀ + m₁ * ⌈Real.logb 2 t⌉₊) :
    u p ≤ ((2 : ℝ) ^ (n * (m₀ + m₁)) * u q) * t ^ (n * m₁) := by
  calc
    u p ≤ ((2 : ℝ) ^ n) ^ m * u q := harmonicProfile_le_harnackChain hn hD hDc hu hu0 huD hLap chain
    _ ≤ ((2 : ℝ) ^ (n * (m₀ + m₁)) * t ^ (n * m₁)) * u q :=
      mul_le_mul_of_nonneg_right (harnackChainFactor_le_of_dyadic_length (n := n) ht hm) (hu0 q)
    _ = _ := by ring

/-- Logarithmic interior chains and exterior corkscrews imply the Carleson
bound at a positive reference value. The open balls that witness the
chains need only lie inside the domain. -/
theorem exists_carlesonBound_of_harmonic_harnackChains {n : ℕ} (hn : 0 < n)
    {a m₀ m₁ : ℝ} (ha : 0 < a) (hm₁ : 0 ≤ m₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient n)} (_ : IsOpen D) (_ : Dᶜ.Nonempty)
      (o : Ambient n) {r : ℝ} (_ : 0 < r)
      {u : Ambient n → ℝ} (_ : Continuous u) (_ : ∀ x, 0 ≤ u x)
      (_ : ∀ x ∉ D, u x = 0)
      (_ : ContDiffOn ℝ 3 u D) (_ : ∀ x ∈ D, (Δ u) x = 0)
      (q : Ambient n) (_ : 0 < u q)
      (_ : ∀ p ∈ D ∩ closedBall o (2 * r),
        ∃ (m : ℕ) (_ : InteriorHarnackChain D p q m),
          (m : ℝ) ≤ m₀ + m₁ * Real.log (r / Metric.infDist p Dᶜ))
      (_ : ∀ x ∈ frontier D ∩ closedBall o (3 * r), ∀ s : ℝ, 0 < s → s ≤ r →
        ∃ z : Ambient n, dist z x ≤ s ∧ ball z (a * s) ⊆ Dᶜ),
      ∀ p ∈ D ∩ closedBall o r, u p ≤ C * u q := by
  let A : ℝ := m₁ * (n : ℝ) * Real.log 2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hm₁ (by positivity)) (Real.log_nonneg (by norm_num))
  obtain ⟨C, hC, hCarleson⟩ := exists_carlesonBound_of_harmonic_corkscrew hn ha hA
  let factor : ℝ := (2 : ℝ) ^ ((n : ℝ) * m₀)
  have hFactor : 0 < factor := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C * factor, mul_pos hC hFactor, ?_⟩
  intro D hD hDc o r hr u hu hu0 hzero huD hLap q hq hChain hExterior p hp
  have hPoly (x : Ambient n) (hx : x ∈ D ∩ closedBall o (2 * r)) :
      u x ≤ (factor * u q) * (r / Metric.infDist x Dᶜ) ^ A := by
    obtain ⟨m, chain, hm⟩ := hChain x hx
    have hPos := (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 (notMem_compl_iff.mpr hx.1)
    exact harmonicProfile_le_polynomial_of_harnackChain hn hD hDc hu hu0 huD hLap
      chain (div_pos hr hPos) hm
  rw [mul_assoc]
  exact hCarleson hD hDc o hr hu hu0 hzero huD hLap
    (mul_pos hFactor hq) hPoly hExterior p hp

end Harmonic
