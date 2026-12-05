module

public import ABG4.PhysicalLongLag
import ABG4.TaperedGenerator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! A quantitative radial test for the distributional planar flux identity. -/

public section
namespace ABG4.PhysicalLongLag

open Harmonic Set Metric MeasureTheory TaperedGenerator
open scoped ContDiff Laplacian ENNReal

noncomputable section

private theorem positivePower_contDiff_three (n : ℕ) : ContDiff ℝ 3 (positivePower (n+4)) := by
  have he : deriv (positivePower (n+4)) = fun x => (↑(n+4) : ℝ)*positivePower (n+3) x :=
    funext (fun x => (positivePower_hasDeriv (n+2) x).deriv)
  rw [show (3 : ℕ∞ω) = 2+1 by rfl, contDiff_succ_iff_deriv, he]
  exact ⟨fun x => (positivePower_hasDeriv (n+2) x).differentiableAt,
    by simp, contDiff_const.mul (positivePower_contDiff_two n)⟩

/-- The septic transition is extended by its constant endpoint values. -/
private def transition (u : ℝ) : ℝ :=
  1 - 35 * positivePower 4 u + 84 * positivePower 5 u - 70 * positivePower 6 u +
    20 * positivePower 7 u - 35 * positivePower 4 (u - 1) - 84 * positivePower 5 (u - 1) -
    70 * positivePower 6 (u - 1) - 20 * positivePower 7 (u - 1)

private theorem transition_contDiff : ContDiff ℝ 3 transition := by
  unfold transition
  have hd (n : ℕ) : ContDiff ℝ 3 (positivePower (n+4)) := positivePower_contDiff_three n
  have hs : ContDiff ℝ 3 (fun u : ℝ => u - 1) := contDiff_id.sub contDiff_const
  have hleft : ContDiff ℝ 3 (fun u => 1 - 35 * positivePower 4 u +
      84 * positivePower 5 u - 70 * positivePower 6 u + 20 * positivePower 7 u) :=
    (((contDiff_const.sub (contDiff_const.mul (hd 0))).add
      (contDiff_const.mul (hd 1))).sub (contDiff_const.mul (hd 2))).add
      (contDiff_const.mul (hd 3))
  exact (((hleft.sub (contDiff_const.mul ((hd 0).comp hs))).sub
    (contDiff_const.mul ((hd 1).comp hs))).sub (contDiff_const.mul ((hd 2).comp hs))).sub
    (contDiff_const.mul ((hd 3).comp hs))

private theorem transition_of_nonpos {u : ℝ} (hu : u ≤ 0) : transition u = 1 := by
  simp [transition, positivePower, max_eq_right hu,
    max_eq_right (show u - 1 ≤ 0 by linarith)]

private theorem transition_of_one_le {u : ℝ} (hu : 1 ≤ u) : transition u = 0 := by
  simp only [transition, positivePower, max_eq_left (show 0 ≤ u by linarith),
    max_eq_left (sub_nonneg.mpr hu)]
  ring

private theorem transition_nonnegative (u : ℝ) : 0 ≤ transition u := by
  rcases le_total u 0 with hu | hu
  · simp [transition_of_nonpos hu]
  rcases le_total 1 u with h1 | h1
  · simp [transition_of_one_le h1]
  have he : transition u = (1 - u)^4 * (1 + 4*u + 10*u^2 + 20*u^3) := by
    simp only [transition, positivePower, max_eq_left hu, max_eq_right (sub_nonpos.mpr h1),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 7 ≠ 0)]
    ring
  rw [he]
  positivity

private def transitionFirst (u : ℝ) : ℝ :=
  -140 * positivePower 3 u + 420 * positivePower 4 u - 420 * positivePower 5 u +
    140 * positivePower 6 u - 140 * positivePower 3 (u - 1) - 420 * positivePower 4 (u - 1) -
    420 * positivePower 5 (u - 1) - 140 * positivePower 6 (u - 1)

private def transitionSecond (u : ℝ) : ℝ :=
  -420 * positivePower 2 u + 1680 * positivePower 3 u - 2100 * positivePower 4 u +
    840 * positivePower 5 u - 420 * positivePower 2 (u - 1) - 1680 * positivePower 3 (u - 1) -
    2100 * positivePower 4 (u - 1) - 840 * positivePower 5 (u - 1)

private theorem transition_hasDeriv (u : ℝ) : HasDerivAt transition (transitionFirst u) u := by
  have hs := (hasDerivAt_id u).sub_const 1
  have h4 := (positivePower_hasDeriv 2 u).const_mul 35
  have h5 := (positivePower_hasDeriv 3 u).const_mul 84
  have h6 := (positivePower_hasDeriv 4 u).const_mul 70
  have h7 := (positivePower_hasDeriv 5 u).const_mul 20
  have h4' := ((positivePower_hasDeriv 2 (u - 1)).comp u hs).const_mul 35
  have h5' := ((positivePower_hasDeriv 3 (u - 1)).comp u hs).const_mul 84
  have h6' := ((positivePower_hasDeriv 4 (u - 1)).comp u hs).const_mul 70
  have h7' := ((positivePower_hasDeriv 5 (u - 1)).comp u hs).const_mul 20
  have he := ((((((((hasDerivAt_const u (1 : ℝ)).sub h4).add h5).sub h6).add h7).sub
    h4').sub h5').sub h6').sub h7'
  convert he using 1
  · rfl
  · norm_num [transitionFirst]
    ring

private theorem transitionFirst_hasDeriv (u : ℝ) :
    HasDerivAt transitionFirst (transitionSecond u) u := by
  have hs := (hasDerivAt_id u).sub_const 1
  have h3 := (positivePower_hasDeriv 1 u).const_mul (-140)
  have h4 := (positivePower_hasDeriv 2 u).const_mul 420
  have h5 := (positivePower_hasDeriv 3 u).const_mul 420
  have h6 := (positivePower_hasDeriv 4 u).const_mul 140
  have h3' := ((positivePower_hasDeriv 1 (u - 1)).comp u hs).const_mul 140
  have h4' := ((positivePower_hasDeriv 2 (u - 1)).comp u hs).const_mul 420
  have h5' := ((positivePower_hasDeriv 3 (u - 1)).comp u hs).const_mul 420
  have h6' := ((positivePower_hasDeriv 4 (u - 1)).comp u hs).const_mul 140
  have he := (((((((h3.add h4).sub h5).add h6).sub h3').sub h4').sub h5').sub h6')
  convert he using 1
  · rfl
  · norm_num [transitionSecond]
    ring

private theorem transition_deriv_vals {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    transitionFirst u = -140 * (u * (1 - u))^3 ∧
      transitionSecond u = -420 * (u * (1 - u))^2 * (1 - 2*u) := by
  constructor <;>
    simp [transitionFirst, transitionSecond, positivePower, max_eq_left h0,
      max_eq_right (sub_nonpos.mpr h1)] <;> ring

private theorem transition_deriv_zero_low {u : ℝ} (hu : u ≤ 0) :
    transitionFirst u = 0 ∧ transitionSecond u = 0 := by
  constructor <;>
    simp [transitionFirst, transitionSecond, positivePower, max_eq_right hu,
      max_eq_right (show u - 1 ≤ 0 by linarith)]

private theorem transition_deriv_zero_high {u : ℝ} (hu : 1 ≤ u) :
    transitionFirst u = 0 ∧ transitionSecond u = 0 := by
  constructor <;>
    simp only [transitionFirst, transitionSecond, positivePower,
      max_eq_left (show 0 ≤ u by linarith), max_eq_left (sub_nonneg.mpr hu)] <;> ring

private theorem minus_transitionFirst_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    -transitionFirst u ≤ 35/16 := by
  rw [(transition_deriv_vals h0 h1).1]
  have ht : u * (1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u - 1/2)]
  have hp := pow_le_pow_left₀ (mul_nonneg h0 (sub_nonneg.mpr h1)) ht 3
  norm_num at hp ⊢
  linarith

/-- The square of the second derivative is controlled by an exact polynomial certificate. -/
private theorem minus_transitionSecond_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    -transitionSecond u ≤ 8 := by
  rw [(transition_deriv_vals h0 h1).2]
  let t := u * (1-u)
  change -(-420 * t^2 * (1-2*u)) ≤ 8
  have ht : 0 ≤ t := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hpoly : 0 ≤ 500*t^3+75*t^2+10*t+1 := by positivity
  have hcert : t^4*(1-4*t) ≤ 1/3125 := by
    have he : 1/3125 - t^4*(1-4*t) =
        (5*t-1)^2*(500*t^3+75*t^2+10*t+1)/3125 := by ring
    have hp : 0 ≤ (5*t-1)^2*(500*t^3+75*t^2+10*t+1)/3125 := by positivity
    linarith
  have hsquare : (-(-420 * t^2 * (1-2*u)))^2 = 420^2*(t^4*(1-4*t)) := by
    dsimp [t]
    ring
  have hbound : (-(-420 * t^2 * (1-2*u)))^2 ≤ 64 := by
    rw [hsquare]
    norm_num at *
    linarith
  by_contra! h
  have := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 8)  (by decide : 2 ≠ 0)
  norm_num at this
  linarith

private theorem transitionSecond_nonneg {u : ℝ} (hm : 1/2 ≤ u) (h1 : u ≤ 1) :
    0 ≤ transitionSecond u := by
  rw [(transition_deriv_vals (by linarith) h1).2]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sq_nonneg _)) (by linarith)

private def profile (v : ℝ) : ℝ := transition ((v - 1) / 3)

private theorem profile_contDiff : ContDiff ℝ 3 profile := by
  exact transition_contDiff.comp (by fun_prop : ContDiff ℝ 3 (fun v : ℝ => (v-1)/3))

private theorem profile_deriv (v : ℝ) : deriv profile v = transitionFirst ((v-1)/3) / 3 := by
  have hs := ((hasDerivAt_id v).sub_const 1).div_const 3
  change deriv (fun x : ℝ => transition ((x-1)/3)) v = _
  simpa [Function.comp_def, div_eq_mul_inv] using
    ((transition_hasDeriv ((v-1)/3)).comp v hs).deriv

private theorem profile_second (v : ℝ) :
    iteratedDeriv 2 profile v = transitionSecond ((v-1)/3) / 9 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv profile = _ from funext profile_deriv]
  have hs := ((hasDerivAt_id v).sub_const 1).div_const 3
  have he := (((transitionFirst_hasDeriv ((v-1)/3)).comp v hs).div_const 3).deriv
  convert he using 1
  simp
  ring

private def squaredRadius (z : Ambient 3) (r : ℝ) (y : Ambient 3) : ℝ :=
  ‖y-z‖ ^ 2 / r^2

private def radialTest (z : Ambient 3) (r : ℝ) (y : Ambient 3) : ℝ :=
  profile (squaredRadius z r y)

private theorem radialTest_contDiff (z : Ambient 3) (r : ℝ) : ContDiff ℝ 3 (radialTest z r) := by
  have hsub : ContDiff ℝ 3 (fun y : Ambient 3 => y-z) := contDiff_id.sub contDiff_const
  exact profile_contDiff.comp ((hsub.norm_sq (𝕜 := ℝ)).div_const (r^2))

private theorem radialTest_laplacian (z y : Ambient 3) (r : ℝ) :
    (Δ (radialTest z r)) y =
      let v := squaredRadius z r y
      let u := (v-1)/3
      (4*v*(transitionSecond u/9) + 2*transitionFirst u) / r^2 := by
  have he (w : Ambient 3) : (r^2)⁻¹ * ‖w-z‖^2 = squaredRadius z r w := by
    unfold squaredRadius
    rw [div_eq_mul_inv, mul_comm]
  have hrewrite : radialTest z r = fun w : Ambient 3 => profile ((r^2)⁻¹ * ‖w-z‖^2) :=
    funext fun w => congrArg profile (he w).symm
  rw [hrewrite, laplacian_radialProfile (profile_contDiff.of_le (by norm_num)), he,
    profile_deriv, profile_second]
  push_cast
  ring

private theorem radialTest_laplacian_zero {z y : Ambient 3} {r : ℝ}
    (h : squaredRadius z r y ≤ 1 ∨ 4 ≤ squaredRadius z r y) :
    (Δ (radialTest z r)) y = 0 := by
  rw [radialTest_laplacian]
  dsimp only
  rcases h with h | h
  · obtain ⟨h1,h2⟩ := transition_deriv_zero_low (show (squaredRadius z r y-1)/3 ≤ 0 by linarith)
    simp [h1,h2]
  · obtain ⟨h1,h2⟩ := transition_deriv_zero_high (show 1 ≤ (squaredRadius z r y-1)/3 by linarith)
    simp [h1,h2]

private theorem squaredRadius_le {z y : Ambient 3} {r a : ℝ} (hr : 0 < r)
    (h : dist y z ≤ a*r) : squaredRadius z r y ≤ a^2 := by
  rw [squaredRadius, div_le_iff₀ (sq_pos_of_pos hr), ← dist_eq_norm]
  calc
    dist y z ^ 2 ≤ (a*r)^2 := pow_le_pow_left₀ dist_nonneg h _
    _ = a^2*r^2 := mul_pow ..

private theorem le_squaredRadius {z y : Ambient 3} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (h : a*r ≤ dist y z) : a^2 ≤ squaredRadius z r y := by
  rw [squaredRadius, le_div_iff₀ (sq_pos_of_pos hr), ← dist_eq_norm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha hr.le) h _

private theorem negativeLaplacian_le_of_mid_le (z y : Ambient 3) {r : ℝ} (hr : 0 < r)
    (hv : 5/2 ≤ squaredRadius z r y) (hv' : squaredRadius z r y ≤ 4) :
    max (-(Δ (radialTest z r)) y) 0 ≤ (35/8)/r^2 := by
  set v := squaredRadius z r y
  let u := (v-1)/3
  have hu : 1/2 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  rw [radialTest_laplacian]
  change max (-((4*v*(transitionSecond u/9) + 2*transitionFirst u)/r^2)) 0 ≤ _
  apply max_le ?_ (by positivity)
  rw [← neg_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hr)]
  have hv₀ : 0 ≤ v := by linarith
  have hs := transitionSecond_nonneg hu hu'
  have hp : 0 ≤ 4*v*(transitionSecond u/9) := by positivity
  have hf := minus_transitionFirst_le (show 0 ≤ u by linarith) hu'
  linarith

private theorem negativeLaplacian_le (z y : Ambient 3) {r : ℝ} (hr : 0 < r)
    (hv : 1 ≤ squaredRadius z r y) (hv' : squaredRadius z r y ≤ 4) :
    max (-(Δ (radialTest z r)) y) 0 ≤ (35/8)/r^2 + (80/9)/r^2 := by
  by_cases hm : 5/2 ≤ squaredRadius z r y
  · exact (negativeLaplacian_le_of_mid_le z y hr hm hv').trans (le_add_of_nonneg_right (by positivity))
  set v := squaredRadius z r y
  let u := (v-1)/3
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  rw [radialTest_laplacian]
  change max (-((4*v*(transitionSecond u/9) + 2*transitionFirst u)/r^2)) 0 ≤ _
  apply max_le ?_ (by positivity)
  rw [← add_div, ← neg_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hr)]
  have hv₀ : 0 ≤ v := by linarith
  have hs := minus_transitionSecond_le hu hu'
  have hp₁ : 4*v*(-transitionSecond u/9) ≤ 4*v*(8/9) := by gcongr
  have hp₂ : 4*v*(8/9) ≤ 80/9 := by linarith [lt_of_not_ge hm]
  have hf := minus_transitionFirst_le hu hu'
  linarith

private theorem volume_real_ball (z : Ambient 3) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (ball z a) = a^3*(Real.pi*4/3) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (by positivity)]

private theorem ring_integral (z : Ambient 3) {r a c : ℝ} (hr : 0 < r) (ha : 1 ≤ a) :
    (∫ y, (ball z (a*r) \ ball z r).indicator (fun _ : Ambient 3 => c/r^2) y) =
    (a^3-1)*(Real.pi*4/3)*c*r := by
  have hSub : ball z r ⊆ ball z (a*r) := ball_subset_ball (by nlinarith)
  have har : 0 ≤ a*r := by positivity
  rw [integral_indicator_const _ (measurableSet_ball.diff measurableSet_ball), smul_eq_mul,
    measureReal_sdiff hSub measurableSet_ball measure_ball_lt_top.ne,
    volume_real_ball z har, volume_real_ball z hr.le]
  field_simp

private theorem ring_indicator_integrable (z : Ambient 3) (r a c : ℝ) :
    Integrable ((ball z (a*r) \ ball z r).indicator (fun _ : Ambient 3 => c/r^2)) := by
  exact (integrableOn_const
    (measure_ne_top_of_subset sdiff_subset (measure_ball_lt_top (μ := volume)).ne)).integrable_indicator
      (measurableSet_ball.diff measurableSet_ball)

private theorem radialTest_compact (z : Ambient 3) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialTest z r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (2*r))
  intro y hy
  by_contra h
  have hd : 2*r ≤ dist y z := le_of_lt (lt_of_not_ge (fun hle => h (mem_closedBall.mpr hle)))
  have hv := le_squaredRadius hr (show 0 ≤ (2:ℝ) by norm_num) hd
  change radialTest z r y ≠ 0 at hy
  exact hy (transition_of_one_le (by norm_num at hv; linarith))

private theorem radialTest_laplacian_support (z : Ambient 3) {r : ℝ} (hr : 0 < r) :
    Function.support (Δ (radialTest z r)) ⊆ closedBall z (2*r) := by
  intro y hy
  by_contra h
  have hd : 2*r ≤ dist y z := le_of_lt (lt_of_not_ge (fun hle => h (mem_closedBall.mpr hle)))
  have hv := le_squaredRadius hr (show 0 ≤ (2:ℝ) by norm_num) hd
  exact hy (radialTest_laplacian_zero (Or.inr (by norm_num at hv; exact hv)))

private theorem radialTest_laplacian_integral (z : Ambient 3) {r : ℝ} (hr : 0 < r) :
    (∫ y, |(Δ (radialTest z r)) y|) ≤ (255838/525)*r := by
  let L := Δ (radialTest z r)
  let N := fun y => max (-L y) 0
  -- The second radial derivative is nonnegative past the rational split at radius (8/5)r.
  let A := (ball z (2*r) \ ball z r).indicator (fun _ : Ambient 3 => (35/8)/r^2)
  let B := (ball z ((8/5)*r) \ ball z r).indicator (fun _ : Ambient 3 => (80/9)/r^2)
  have hf : ContDiff ℝ 2 (radialTest z r) := (radialTest_contDiff z r).of_le (by norm_num)
  have hc := radialTest_compact z hr
  have hL : Integrable L := (continuous_laplacian_of_contDiff hf).integrable_of_hasCompactSupport
    (hasCompactSupport_laplacian hc)
  have hzero : (∫ y, L y) = 0 := by
    symm
    simpa using (integral_mul_laplacian_eq hf
      (contDiff_const : ContDiff ℝ 2 (fun _ : Ambient 3 => (1:ℝ))) hc)
  have hN : Integrable N := hL.neg_part
  have hA : Integrable A := ring_indicator_integrable z r 2 (35/8)
  have hB : Integrable B := ring_indicator_integrable z r (8/5) (80/9)
  have hDom (y : Ambient 3) : N y ≤ A y + B y := by
    by_cases hi : y ∈ ball z r
    · have hv := squaredRadius_le hr (a := 1) (by simpa using (mem_ball.mp hi).le : dist y z ≤ 1*r)
      simp [N, L, radialTest_laplacian_zero (Or.inl (by simpa using hv)), A, B, hi]
    by_cases ho : y ∈ ball z (2*r)
    · have h1 : 1 ≤ squaredRadius z r y := by
        simpa using le_squaredRadius hr (a := 1) (by norm_num)
          (by simpa using le_of_not_gt (mt mem_ball.mpr hi) : 1*r ≤ dist y z)
      have h4 : squaredRadius z r y ≤ 4 := by
        have hv := squaredRadius_le hr (a := 2) (mem_ball.mp ho).le
        norm_num at hv
        exact hv
      by_cases hm : y ∈ ball z ((8/5)*r)
      · simpa [N, L, A, B, ho, hi, hm] using negativeLaplacian_le z y hr h1 h4
      · have hmid : 5/2 ≤ squaredRadius z r y := by
          have h := le_squaredRadius hr (a := 8/5) (by norm_num) (le_of_not_gt (mt mem_ball.mpr hm))
          norm_num at h
          linarith
        simpa [N, L, A, B, ho, hi, hm] using negativeLaplacian_le_of_mid_le z y hr hmid h4
    · have h4 : 4 ≤ squaredRadius z r y := by
        have hv := le_squaredRadius hr (a := 2) (by norm_num) (le_of_not_gt (mt mem_ball.mpr ho))
        norm_num at hv
        exact hv
      have hm : y ∉ ball z ((8/5)*r) := fun h => ho (ball_subset_ball (by linarith) h)
      simp [N, L, radialTest_laplacian_zero (Or.inr h4), A, B, ho, hm]
  have hBound : (∫ y, N y) ≤ (∫ y, A y) + (∫ y, B y) := by
    rw [← integral_add hA hB]
    exact integral_mono hN (hA.add hB) hDom
  -- The compactly supported test has zero total Laplacian.
  have hAbs : (∫ y, |L y|) = 2 * ∫ y, N y := by
    calc
      _ = ∫ y, L y + 2*N y := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [N]
        by_cases h : 0 ≤ L y
        · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
          ring
        · rw [abs_of_neg (lt_of_not_ge h), max_eq_left (by linarith)]
          ring
      _ = _ := by
        rw [integral_add hL (hN.const_mul 2), integral_const_mul, hzero, zero_add]
  have hπ : Real.pi ≤ 22/7 := by linarith [Real.pi_lt_d4]
  change (∫ y, |L y|) ≤ _
  rw [hAbs]
  apply (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans
  simp only [A, B, ring_integral z hr (show 1 ≤ (2:ℝ) by norm_num),
    ring_integral z hr (show 1 ≤ (8/5:ℝ) by norm_num)]
  have hπr : Real.pi * r ≤ (22/7)*r := mul_le_mul_of_nonneg_right hπ hr.le
  linarith

/-- In dimension three the upper flux test exists at each center and positive radius,
with the quantitative bound required by the physical long-lag argument. -/
theorem upperFluxCutoff_nonempty (z : Ambient 3) (r : ℝ) (hr : 0 < r) :
    Nonempty (UpperFluxCutoff z r) := by
  refine ⟨{
    f := radialTest z r
    smooth := radialTest_contDiff z r
    compact := radialTest_compact z hr
    nonnegative := fun y => transition_nonnegative _
    plateau := ?_
    lapSupport := radialTest_laplacian_support z hr
    lapCont := continuous_laplacian_of_contDiff ((radialTest_contDiff z r).of_le (by norm_num))
    lapIntegral := by
      apply (radialTest_laplacian_integral z hr).trans
      norm_num
      linarith }⟩
  intro y hy
  have hv : squaredRadius z r y ≤ 1 := by
    simpa using squaredRadius_le hr (a := 1) (by simpa using (mem_ball.mp hy).le)
  change 1 ≤ transition ((squaredRadius z r y - 1)/3)
  rw [transition_of_nonpos (by linarith)]

end

end ABG4.PhysicalLongLag
