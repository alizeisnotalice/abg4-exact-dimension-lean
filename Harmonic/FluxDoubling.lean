module

public import Harmonic.HarnackProfile
public import Harmonic.LocalizedFluxBumps
public import Harmonic.OutwardPotential
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

/-!
# Local doubling of planar Brownian entrance flux

The two localized Laplacian tests use the same reference interior corkscrew.
Two short interior Harnack steps control the lower test. The upper test uses
the Carleson estimate on the double observation ball, obtained from the
explicit logarithmic interior chains and exterior corkscrews.
-/

open Metric MeasureTheory Set Filter
open scoped ContDiff ENNReal Laplacian

public section

namespace Harmonic

noncomputable section

variable {n : ℕ}

/-- The actual outward flux potential is smooth inside its domain. Clipping the
height data preserves its Brownian exit expectation at interior poles. -/
theorem contDiffOn_planarFluxPotential {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) :
    ContDiffOn ℝ ∞ (planarFluxPotential D) D := by
  let f : Ambient (n + 1) → ℝ := fun y ↦ max (-H) (min (planarHeight y) 0)
  have hf : Measurable f :=
    (continuous_const.max (continuous_planarHeight.min continuous_const)).measurable
  have hfB (y : Ambient (n + 1)) : ‖f y‖ ≤ |H| := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_abs_self H)).trans (le_max_left _ _),
      max_le (neg_le_abs H) ((min_le_right _ _).trans (abs_nonneg H))⟩
  have hFin (y : Ambient (n + 1)) (_ : y ∈ D) := planar_ae_finiteExit y hLower
  have hMean (y : Ambient (n + 1)) (hy : y ∈ D) :
      exitPotential D f y = exitPotential D planarHeight y := by
    apply integral_congr_ae
    filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower y] with p hp
    have hmin : min (-H) (planarHeight y) = -H := min_eq_left (hLower y hy)
    have hp₀ : -H ≤ planarHeight p := hmin ▸ hp.1
    exact (show max (-H) (min (planarHeight p) 0) = planarHeight p by
      rw [min_eq_left hp.2, max_eq_right hp₀])
  have hHeight : ContDiff ℝ ∞ (planarHeight (n := n)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff
  refine (hHeight.contDiffOn.sub (contDiffOn_exitPotential (Nat.succ_pos n) hD hFin hf hfB)).congr
    (fun y hy ↦ ?_)
  rw [planarFluxPotential_eq_exitPotential, hMean y hy]

private def halfBallHarnackChain {N : ℕ} {D : Set (Ambient N)}
    {w y : Ambient N} {R : ℝ} (hR : 0 < R) (hBall : ball w R ⊆ D)
    (hy : y ∈ ball w (R / 2)) : InteriorHarnackChain D w y 2 := by
  let m := midpoint ℝ w y
  let c : ℕ → Ambient N := fun j ↦ if j = 0 then w else if j = 1 then m else y
  have hwm : dist w m = dist w y / 2 := by
    rw [show m = midpoint ℝ w y from rfl, dist_left_midpoint]
    norm_num [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  have hmy : dist m y = dist y w / 2 := by
    rw [show m = midpoint ℝ w y from rfl, dist_midpoint_right, dist_comm w y]
    norm_num [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  have hy' := mem_ball.mp hy
  have hMid : dist m w ≤ R / 4 := by
    rw [dist_comm m w, hwm, dist_comm w y]
    linarith
  refine ⟨c, fun _ ↦ R / 4, by simp [c], by simp [c], fun _ _ ↦ by positivity, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · change dist w m ≤ R / 4
      simpa only [dist_comm w m] using hMid
    · change dist m y ≤ R / 4
      linarith
  · intro j hj
    interval_cases j
    · change ball m (2 * (R / 4)) ⊆ D
      exact (ball_subset_ball' (by linarith : 2 * (R / 4) + dist m w ≤ R)).trans hBall
    · change ball y (2 * (R / 4)) ⊆ D
      exact (ball_subset_ball' (by linarith : 2 * (R / 4) + dist y w ≤ R)).trans hBall

/-- The planar entrance flux is positive on the observation ball and doubles across
its first two scales. The logarithmic chain bound uses the same interior corkscrew
as the lower test, with exterior corkscrews for the Carleson comparison at scale
`4*r`. Pointwise exterior corkscrews on the boundary give continuity of the
actual potential. The constant is uniform in the domain, depth, center and radius. -/
theorem planarEntranceMeasure_doubling_of_log_harnackChains (n : ℕ)
    {a m₀ m₁ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hm₁ : 0 ≤ m₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (Ambient (n + 1))} (hD : IsOpen D)
      (_ : IsConnected D) (_ : upperHalfSpace n ⊆ D) {H : ℝ}
      (_ : ∀ y ∈ D, -H ≤ planarHeight y)
      (_ : ∀ b ∈ frontier D, ∃ a' R : ℝ, 0 < a' ∧ 0 < R ∧
        ∀ s, 0 < s → s ≤ R →
          ∃ z : Ambient (n + 1), dist z b ≤ s ∧ ball z (a' * s) ⊆ Dᶜ)
      (x : Ambient (n + 1)) {r : ℝ} (_ : 0 < r) (z w : Ambient (n + 1)),
      z ∈ ball x (r / 8) → w ∈ ball x (r / 8) →
      ball z (a * r / 8) ⊆ Dᶜ → ball w (a * r / 8) ⊆ D →
      (∀ p ∈ D ∩ closedBall x (8 * r),
        ∃ (m : ℕ) (_ : InteriorHarnackChain D p w m),
          (m : ℝ) ≤ m₀ + m₁ * Real.log ((4 * r) / Metric.infDist p Dᶜ)) →
      (∀ b ∈ frontier D ∩ closedBall x (12 * r), ∀ s, 0 < s → s ≤ 4 * r →
        ∃ z' : Ambient (n + 1), dist z' b ≤ s ∧ ball z' (a * s) ⊆ Dᶜ) →
      0 < planarEntranceMeasure hD (ball x r) ∧
        planarEntranceMeasure hD (ball x (2 * r)) ≤
          ENNReal.ofReal C * planarEntranceMeasure hD (ball x r) := by
  obtain ⟨Clo, hClo, hTestLo⟩ := planarFlux_lower_of_corkscrew_profile (n := n) ha ha₁
  obtain ⟨Cup, hCup, hTestUp⟩ := planarFlux_upper_of_profile n
  obtain ⟨Ccar, hCcar, hCarl⟩ :=
    exists_carlesonBound_of_harmonic_harnackChains (Nat.succ_pos n) (m₀ := m₀) ha hm₁
  let F : ℝ := ((2 : ℝ) ^ (n + 1)) ^ (2 : ℕ)
  let B : ℝ := (2 : ℝ) ^ (n + 1) / 4
  let C : ℝ := Cup * B * Ccar * F / Clo
  have hF : 0 < F := by dsimp [F]; positivity
  have hC : 0 < C := by dsimp [C, B]; positivity
  refine ⟨C, hC, ?_⟩
  intro D hD hConnected hUpper H hLower hExteriorGlobal x r hr z w hz hw hExterior hInterior
    hChains hExteriorWindow
  let U := planarFluxPotential D
  let ν := planarEntranceMeasure hD
  let R := a * r / 8
  have hR : 0 < R := by dsimp [R]; positivity
  have hDc : Dᶜ.Nonempty := ⟨z, hExterior (mem_ball_self hR)⟩
  have hwD : w ∈ D := hInterior (mem_ball_self hR)
  have hUw : 0 < U w := planarFluxPotential_pos hD hConnected hUpper hLower hwD
  have hU : Continuous U := continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLower
    hExteriorGlobal
  have hU₀ : ∀ p, 0 ≤ U p := planarFluxPotential_nonneg hD hUpper hLower
  have hUext : ∀ p ∉ D, U p = 0 := fun _ hp ↦ planarFluxPotential_eq_zero_of_notMem hD hp
  have hUD : ContDiffOn ℝ 3 U D :=
    (contDiffOn_planarFluxPotential hD hUpper hLower).of_le (by simp)
  have hΔ : ∀ p ∈ D, (Δ U) p = 0 := by
    intro p hp
    exact (harmonicOnNhd_planarFluxPotential hD hUpper hLower p hp).2.eq_of_nhds
  have hLocalLo : ∀ p ∈ ball w (a * r / 16), U w / F ≤ U p := by
    intro p hp
    have hi : p ∈ ball w (R / 2) := by
      rw [show R / 2 = a * r / 16 by dsimp [R]; ring]
      exact hp
    have h := harmonicProfile_le_harnackChain (Nat.succ_pos n)
      hD hDc hU hU₀ hUD hΔ (halfBallHarnackChain hR hInterior hi)
    exact (div_le_iff₀ hF).mpr (by simpa only [F, mul_comm] using h)
  have hLocalCar : ∀ p ∈ D ∩ closedBall x (4 * r), U p ≤ Ccar * U w := by
    refine hCarl hD hDc x (show 0 < 4 * r by positivity) hU hU₀ hUext hUD hΔ w hUw ?_ ?_
    · simpa only [show 2 * (4 * r) = 8 * r by ring] using hChains
    · simpa only [show 3 * (4 * r) = 12 * r by ring] using hExteriorWindow
  have hLocalUp : ∀ p ∈ ball x (2 * (2 * r)), |U p| ≤ Ccar * U w := by
    intro p hp
    by_cases hpD : p ∈ D
    · rw [abs_of_nonneg (hU₀ p)]
      apply hLocalCar p ⟨hpD, ball_subset_closedBall ?_⟩
      rwa [show 2 * (2 * r) = 4 * r by ring] at hp
    · rw [hUext p hpD, abs_zero]
      exact mul_nonneg hCcar.le hUw.le
  have hLo : Clo * (r ^ (n + 1) / r ^ 2) * (U w / F) ≤ ν.real (ball x r) :=
    hTestLo hD hUpper hLower (fun p _ ↦ hU₀ p) hr hz hw hExterior hInterior
      (div_nonneg hUw.le hF.le) hLocalLo
  have hUp : ν.real (ball x (2 * r)) ≤ Cup * ((2 * r) ^ (n + 1) / (2 * r) ^ 2) * (Ccar * U w) :=
    hTestUp hD hUpper hLower x (show 0 < 2 * r by positivity) hLocalUp
  have hScale : (2 * r) ^ (n + 1) / (2 * r) ^ 2 = B * (r ^ (n + 1) / r ^ 2) := by
    dsimp [B]
    simp_rw [mul_pow]
    field_simp [hr.ne']
    ring
  have hMassPos : 0 < ν.real (ball x r) :=
    (show 0 < Clo * (r ^ (n + 1) / r ^ 2) * (U w / F) by positivity).trans_le hLo
  have hMass : ν.real (ball x (2 * r)) ≤ C * ν.real (ball x r) := by
    calc
      _ ≤ Cup * ((2 * r) ^ (n + 1) / (2 * r) ^ 2) * (Ccar * U w) := hUp
      _ = C * (Clo * (r ^ (n + 1) / r ^ 2) * (U w / F)) := by
        rw [hScale]
        dsimp [C]
        field_simp [hClo.ne', hF.ne', hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo hC.le
  have hν : IsFiniteMeasureOnCompacts ν := (planarEntranceMeasure_distributionalFlux hD hUpper hLower).1
  have hSmall : ν (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hBig : ν (ball x (2 * r)) ≠ ⊤ := measure_ball_lt_top.ne
  have hPos : 0 < ν (ball x r) := by
    rw [← ofReal_measureReal hSmall]
    exact ENNReal.ofReal_pos.mpr hMassPos
  refine ⟨hPos, ?_⟩
  simpa only [ENNReal.ofReal_mul hC.le, ofReal_measureReal hSmall, ofReal_measureReal hBig] using
    ENNReal.ofReal_le_ofReal hMass

end

end Harmonic
