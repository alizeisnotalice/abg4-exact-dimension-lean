module

public import ABG5.LocalizedPhaseChains
public import ABG5.ReturnPowerComparison
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Geometric estimates at a local Brownian return window. -/

open Harmonic MeasureTheory Set Metric
open scoped ENNReal

@[expose] public section

namespace ABG5

private theorem nearest_compl_mem_frontier {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D) :
    ∃ x ∈ frontier D, dist p x = Metric.infDist p Dᶜ := by
  obtain ⟨x, hx, hdist⟩ := hD.isClosed_compl.exists_infDist_eq_dist hDc p
  have hd : 0 < Metric.infDist p Dᶜ :=
    (hD.isClosed_compl.notMem_iff_infDist_pos hDc).1 (notMem_compl_iff.mpr hp)
  have hBall : ball p (Metric.infDist p Dᶜ) ⊆ D := by
    intro y hy
    by_contra hyD
    have h := Metric.infDist_le_dist_of_mem (x := p) (show y ∈ Dᶜ from hyD)
    rw [dist_comm] at h
    exact (not_lt_of_ge h) (mem_ball.mp hy)
  have hxC : x ∈ closure D := by
    apply closure_mono hBall
    rw [closure_ball p hd.ne', mem_closedBall, dist_comm, hdist]
  exact ⟨x, ⟨hxC, by simpa only [hD.interior_eq, mem_compl_iff] using hx⟩, hdist.symm⟩


noncomputable section

private theorem geometric_scale {L q t : ℝ} (hL : 1 < L) (hq : 0 < q) (hq₁ : q < 1)
    (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ k : ℕ, t * L ^ k ≤ 1 ∧ q ^ k ≤ q⁻¹ * t ^ (-Real.log q / Real.log L) := by
  let v := Real.logb L (1 / t)
  have hv : 0 ≤ v := Real.logb_nonneg hL ((le_div_iff₀ ht).mpr (by simpa using ht₁))
  let k := ⌊v⌋₊
  have hkv : (k : ℝ) ≤ v := Nat.floor_le hv
  have hvk : v - 1 ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one v
    linarith
  refine ⟨k, ?_, ?_⟩
  · have hpow : L ^ k ≤ 1 / t := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le hL (by positivity)).mp hkv
    simpa only [mul_comm] using (le_div_iff₀ ht).mp hpow
  · calc
      q ^ k = q ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ q ^ (v - 1) := Real.rpow_le_rpow_of_exponent_ge hq hq₁.le hvk
      _ = q⁻¹ * t ^ (-Real.log q / Real.log L) := by
        rw [Real.rpow_sub hq, Real.rpow_one, div_eq_mul_inv, mul_comm]
        congr 1
        rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos ht]
        dsimp [v, Real.logb]
        rw [one_div, Real.log_inv]
        congr 1
        ring

namespace ReturnWindow

variable {n : ℕ} (W : ReturnWindow n)

/-- The physical boundary target in the ball of half the entrance radius. -/
def innerTarget : Set (Ambient (n + 1)) :=
  W.domainᶜ ∩ ball W.center (W.innerRadius / 2)

/-- Inner-sphere entrances with at least the prescribed clearance. -/
def goodEntry (s : ℝ) : Set (Ambient (n + 1)) :=
  {z | s * W.innerRadius ≤ infDist z W.domainᶜ}

theorem measurableSet_innerTarget : MeasurableSet W.innerTarget :=
  W.isOpen_domain.measurableSet.compl.inter isOpen_ball.measurableSet

theorem measurableSet_goodEntry (s : ℝ) : MeasurableSet (W.goodEntry s) :=
  measurableSet_le measurable_const (continuous_infDist_pt (s := W.domainᶜ)).measurable

theorem innerTarget_subset_innerBall (hr : 0 < W.innerRadius) :
    W.innerTarget ⊆ ball W.center W.innerRadius :=
  inter_subset_right.trans (ball_subset_ball (by linarith))

theorem isBounded_inside : Bornology.IsBounded W.inside :=
  isBounded_ball.subset inter_subset_right

/-- The target has the full planar entrance mass of the inner half-ball. -/
theorem planar_innerTarget_eq_ball (hOut : upperHalfSpace n ⊆ W.domain)
    {floor : ℝ} (hFloor : ∀ z ∈ W.domain, floor ≤ planarHeight z) :
    planarEntranceMeasure W.isOpen_domain W.innerTarget =
      planarEntranceMeasure W.isOpen_domain (ball W.center (W.innerRadius / 2)) := by
  rw [planarEntranceMeasure_apply_eq_layer W.isOpen_domain hOut hFloor
        (v := 1) (by norm_num) W.measurableSet_innerTarget,
      planarEntranceMeasure_apply_eq_layer W.isOpen_domain hOut hFloor
        (v := 1) (by norm_num) isOpen_ball.measurableSet]
  apply lintegral_congr
  intro p
  have hp : horizontalLayer 1 p ∈ W.domain := hOut (by
    change 0 < (horizontalLayer 1 p).ofLp (Fin.last n)
    rw [horizontalLayer_height]
    norm_num)
  have hF : ∀ᵐ z ∂harmonicMeasure W.domain (horizontalLayer 1 p), z ∈ frontier W.domain :=
    ae_iff.mpr (harmonicMeasure_frontier_compl W.isOpen_domain hp)
  apply measure_congr
  filter_upwards [hF] with z hz
  have hOutside : z ∈ W.domainᶜ := by
    simpa only [mem_compl_iff, W.isOpen_domain.interior_eq] using hz.2
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hOutside, h⟩⟩

end ReturnWindow

/-- Small-clearance entrances satisfy a power bound from exterior balls
on scales up to a quarter of the entrance radius. -/
theorem exists_clearance_exit_power (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (W : ReturnWindow n), 0 < W.innerRadius → W.center ∈ frontier W.domain →
        (∀ u ∈ frontier W.domain, dist u W.center ≤ 2 * W.innerRadius →
          ∀ t, 0 < t → t ≤ W.innerRadius / 4 →
            ∃ v, dist v u ≤ t ∧ ball v (a*t) ⊆ W.domainᶜ) →
        ∀ s, 0 < s → s < 1/4 → ∀ z ∈ W.entrySet, z ∉ W.goodEntry s →
          harmonicMeasure W.inside z W.innerTarget ≤ ENNReal.ofReal (C * s ^ β) := by
  obtain ⟨L, hL, q, hq, hq₁, hEscape⟩ := exteriorBall_exit_displacement (Nat.zero_lt_succ n) ha
  let ρ := q.toReal
  have hρ : 0 < ρ := ENNReal.toReal_pos hq.ne' (ne_top_of_lt hq₁)
  have hρ₁ : ρ < 1 := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal (ne_top_of_lt hq₁) ENNReal.one_ne_top).2 hq₁
  let β := -Real.log ρ / Real.log L
  have hβ : 0 < β := div_pos (neg_pos.mpr (Real.log_neg hρ hρ₁)) (Real.log_pos hL)
  refine ⟨β, ρ⁻¹ * 4 ^ β, hβ, by positivity, ?_⟩
  intro W hr hx hHoles s hs hs₁ z hz hBad
  have hxOut : W.center ∈ W.domainᶜ := by
    simpa only [mem_compl_iff, W.isOpen_domain.interior_eq] using hx.2
  obtain ⟨u, hu, hdist⟩ := nearest_compl_mem_frontier W.isOpen_domain
    ⟨W.center, hxOut⟩ hz.1
  have hClose : dist z u < s * W.innerRadius := by
    rw [hdist]
    exact lt_of_not_ge hBad
  have hSmall : s * W.innerRadius < W.innerRadius / 4 := by
    linarith only [mul_lt_mul_of_pos_right hs₁ hr]
  have hSphere := mem_sphere.mp hz.2
  have huDist : dist u W.center ≤ 2 * W.innerRadius := by
    linarith [dist_triangle u z W.center, dist_comm u z]
  obtain ⟨k, hk, hqk⟩ := geometric_scale hL hρ hρ₁
    (show 0 < 4*s by positivity) (show 4*s ≤ 1 by linarith)
  have hOuter : s * W.innerRadius * L^k ≤ W.innerRadius / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hk hr.le]
  have hIn : z ∈ W.inside ∩ ball u (s * W.innerRadius) :=
    ⟨W.entrySet_subset_inside hz, mem_ball.mpr hClose⟩
  have hFar : W.innerTarget ⊆ (closedBall u (s * W.innerRadius * L ^ k))ᶜ := by
    intro v hv
    have hvx : dist v W.center < W.innerRadius / 2 := hv.2
    have hdist₁ := dist_triangle z u W.center
    have hdist₂ := dist_triangle u v W.center
    rw [dist_comm u v] at hdist₂
    intro hv'
    have hvu := mem_closedBall.mp hv'
    linarith
  have hSurvive := hEscape W.isOpen_inside W.isBounded_inside (mul_pos hs hr) hIn k
    (by
      intro j hj
      have ht : 0 < s * W.innerRadius * L ^ j := by positivity
      have hts : s * W.innerRadius * L ^ j ≤ W.innerRadius / 4 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL.le hj.le) (by positivity)).trans hOuter
      obtain ⟨v, hv, hvOut⟩ := hHoles u hu huDist _ ht hts
      exact ⟨v, hv, hvOut.trans (compl_subset_compl.mpr W.inside_subset)⟩)
  refine (measure_mono hFar).trans (hSurvive.trans ?_)
  have hρq : ENNReal.ofReal ρ = q := ENNReal.ofReal_toReal (ne_top_of_lt hq₁)
  rw [← hρq, ← ENNReal.ofReal_pow hρ.le]
  apply ENNReal.ofReal_le_ofReal
  rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hs.le, ← mul_assoc] at hqk

private theorem harmonicMeasure_le_rpow_of_logChain {n : ℕ} (hn : 0 < n)
    {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hE : MeasurableSet E)
    {z w : Ambient n} {m : ℕ} (chain : InteriorHarnackChain D z w m)
    {t m₀ m₁ : ℝ} (ht : 0 < t) (hLen : (m:ℝ) ≤ m₀ + m₁ * Real.log t) :
    harmonicMeasure D z E ≤
      ENNReal.ofReal ((2:ℝ) ^ ((n:ℝ)*m₀) * t ^ (m₁*(n:ℝ)*Real.log 2)) *
        harmonicMeasure D w E := by
  have h₁ := harmonicMeasure_le_harnack_chain hn hD hE
    (fun p _ ↦ euclideanWiener_ae_finiteExit hn p hDb)
    chain.center chain.radius m chain.radius_pos chain.step_le chain.ball_subset
  rw [chain.start_eq, chain.end_eq] at h₁
  refine h₁.trans (mul_le_mul_left ?_ _)
  have h₂ := ENNReal.ofReal_le_ofReal (harnackChainFactor_le_rpow_of_length (n := n) ht hLen)
  rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h₂

/-- Logarithmic chains in the shared window give two-sided pointwise
power comparison to the reference pole. -/
theorem ReturnWindow.goodEntrance_bounds {n : ℕ} (W : ReturnWindow n)
    {s m₀ m₁ : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {w z : Ambient (n + 1)}
    (hTo : ∃ m : ℕ, Nonempty (InteriorHarnackChain W.inside z w m) ∧
      (m:ℝ) ≤ m₀ + m₁*Real.log s⁻¹)
    (hFrom : ∃ m : ℕ, Nonempty (InteriorHarnackChain W.inside w z m) ∧
      (m:ℝ) ≤ m₀ + m₁*Real.log s⁻¹)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E) :
    let A := 1 + m₁*((n+1 : ℕ):ℝ)*Real.log 2
    let C := (2:ℝ) ^ (((n+1 : ℕ):ℝ)*m₀)
    ENNReal.ofReal (s ^ A / C) * harmonicMeasure W.inside w E ≤ harmonicMeasure W.inside z E ∧
      harmonicMeasure W.inside z E ≤ ENNReal.ofReal (C * s ^ (-A)) * harmonicMeasure W.inside w E := by
  intro A C
  let α := m₁ * ((n + 1 : ℕ):ℝ) * Real.log 2
  have hA : α ≤ A := by dsimp [A, α]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hCoeff : C * (s⁻¹) ^ α ≤ C * s ^ (-A) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by linarith)) hC.le
  obtain ⟨m, ⟨c⟩, hm⟩ := hTo
  obtain ⟨m', ⟨c'⟩, hm'⟩ := hFrom
  have hPow {p q} {k} (chain : InteriorHarnackChain W.inside p q k)
      (hBudget : (k:ℝ) ≤ m₀ + m₁ * Real.log s⁻¹) :
      harmonicMeasure W.inside p E ≤
        ENNReal.ofReal (C * s ^ (-A)) * harmonicMeasure W.inside q E := by
    refine (harmonicMeasure_le_rpow_of_logChain (Nat.zero_lt_succ n)
      W.isOpen_inside W.isBounded_inside hE chain (inv_pos.mpr hs) hBudget).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) _
  refine ⟨?_, hPow c hm⟩
  have hR := mul_le_mul_right (hPow c' hm') (ENNReal.ofReal (s ^ A / C))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ s^A/C)] at hR
  have hProd : s ^ A / C * (C * s ^ (-A)) = 1 := calc
    _ = s ^ A * s ^ (-A) := by field_simp [hC.ne']
    _ = 1 := by rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  simpa only [hProd, ENNReal.ofReal_one, one_mul] using hR

/-- Iterate the physical flux doubling inequality at the window center
to compare the closed outer ball to the inner exit target. -/
theorem ReturnWindow.outerMass_le_innerTarget {n : ℕ} (W : ReturnWindow n)
    {K floor : ℝ} (hK : 0 ≤ K) (hOut : upperHalfSpace n ⊆ W.domain)
    (hFloor : ∀ z ∈ W.domain, floor ≤ planarHeight z) (hr : 0 < W.innerRadius)
    (hDouble : ∀ t, 0 < t → planarEntranceMeasure W.isOpen_domain (ball W.center (2*t)) ≤
      ENNReal.ofReal K * planarEntranceMeasure W.isOpen_domain (ball W.center t))
    {j : ℕ} (hWide : W.outerRadius < (W.innerRadius / 2) * (2:ℝ)^j) :
    planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius) ≤
      ENNReal.ofReal (K^j) * planarEntranceMeasure W.isOpen_domain W.innerTarget := by
  let ν := planarEntranceMeasure W.isOpen_domain
  let r := W.innerRadius / 2
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hIterate (k : ℕ) : ν (ball W.center (r*(2:ℝ)^k)) ≤
      ENNReal.ofReal K ^ k * ν (ball W.center r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      calc
        _ = ν (ball W.center (2*(r*2^k))) := by rw [mul_left_comm]
        _ ≤ ENNReal.ofReal K * ν (ball W.center (r*2^k)) :=
          hDouble _ (by positivity)
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_right ih (ENNReal.ofReal K)
  rw [W.planar_innerTarget_eq_ball hOut hFloor, ENNReal.ofReal_pow hK]
  exact (measure_mono (closedBall_subset_ball hWide)).trans (hIterate j)

/-- An exterior corkscrew at a scale proportional to the outer radius
controls survival at all smaller entrance spheres of the window. -/
theorem exists_survival_bound_for_enlarged_windows (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, q < 1 ∧
      ∀ (W : ReturnWindow n), 0 < W.innerRadius → L * W.innerRadius ≤ W.outerRadius →
        (∃ v, dist v W.center ≤ W.outerRadius / L ∧
          ball v (a*(W.outerRadius/L)) ⊆ W.domainᶜ) →
        ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q := by
  obtain ⟨R, hR, c, hc, hc₁, hEscape⟩ := exteriorBall_escape_bound (Nat.zero_lt_succ n) ha
  let L := R+1
  have hL : 1 < L := by dsimp [L]; linarith
  have hL₀ : 0 < L := zero_lt_one.trans hL
  refine ⟨L, hL, 1-c, ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne', ?_⟩
  intro W hr hWide hCork z hz
  obtain ⟨v, hv, hvOut⟩ := hCork
  have hle : W.innerRadius ≤ W.outerRadius/L := (le_div_iff₀ hL₀).mpr (by
    simpa only [mul_comm] using hWide)
  let t : Time := ⟨W.outerRadius/L, (hr.le.trans hle)⟩
  have ht : t ≠ 0 := pos_iff_ne_zero.mp (by exact_mod_cast hr.trans_le hle)
  have h := hEscape W.isOpen_domain (x := W.center) (z := v) (r := t) ht
    ((mem_sphere.mp hz.2).le.trans hle) hv hvOut
  have hRadius : (R+1)*(t:ℝ) = W.outerRadius := by
    change L*(W.outerRadius/L) = W.outerRadius
    field_simp
  simpa only [hRadius, ReturnWindow.inside] using h

/-- The interior chains needed for the entrances with sufficient
clearance. Both chains stay in the local window. -/
def ReturnWindow.LogarithmicChains {n : ℕ} (W : ReturnWindow n)
    (pole : Ambient (n+1)) (m₀ m₁ : ℝ) : Prop :=
  ∀ s, 0 < s → s < 1/4 → ∀ z ∈ W.entrySet, z ∈ W.goodEntry s →
    (∃ m : ℕ, Nonempty (InteriorHarnackChain W.inside z pole m) ∧
      (m:ℝ) ≤ m₀ + m₁*Real.log s⁻¹) ∧
    (∃ m : ℕ, Nonempty (InteriorHarnackChain W.inside pole z m) ∧
      (m:ℝ) ≤ m₀ + m₁*Real.log s⁻¹)

/-- Exterior balls, local logarithmic chains, and planar flux doubling
give the data for the repeated-visit power comparison. The bounds are
uniform once the geometric parameters and doubling constant are fixed. -/
theorem exists_returnPowerData_of_geometry (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ L₀ : ℝ, 1 < L₀ ∧ ∃ q : ℝ≥0∞, q < 1 ∧ ∃ β Cbad : ℝ, 0 < β ∧ 0 < Cbad ∧
      ∀ (W : ReturnWindow n) (pole : Ambient (n+1)) {m₀ m₁ K floor : ℝ} {j : ℕ},
        0 < W.innerRadius → L₀ * W.innerRadius ≤ W.outerRadius →
        W.outerRadius < (W.innerRadius / 2) * (2:ℝ)^j →
        W.center ∈ frontier W.domain → pole ∈ W.inside → 0 ≤ K →
        upperHalfSpace n ⊆ W.domain → (∀ z ∈ W.domain, floor ≤ planarHeight z) →
        (∀ u ∈ frontier W.domain, ∀ t, 0 < t →
          ∃ v, dist v u ≤ t ∧ ball v (a*t) ⊆ W.domainᶜ) →
        0 < planarEntranceMeasure W.isOpen_domain (ball W.center (W.innerRadius/2)) →
        (∀ t, 0 < t → planarEntranceMeasure W.isOpen_domain (ball W.center (2*t)) ≤
          ENNReal.ofReal K * planarEntranceMeasure W.isOpen_domain (ball W.center t)) →
        W.LogarithmicChains pole m₀ m₁ →
        ∃ d : LocalReturnPowerData W W.innerTarget pole
          (1 + m₁*((n+1 : ℕ):ℝ)*Real.log 2) β (1/4),
          d.survival = q ∧ d.doublingConstant = K^j ∧
            d.harnackConstant = (2:ℝ)^(((n+1 : ℕ):ℝ)*m₀) ∧ d.badConstant = Cbad := by
  obtain ⟨L₀, hL₀, q, hq, hSurvive⟩ := exists_survival_bound_for_enlarged_windows n ha
  obtain ⟨β, Cbad, hβ, hCbad, hBad⟩ := exists_clearance_exit_power n ha
  refine ⟨L₀, hL₀, q, hq, β, Cbad, hβ, hCbad, ?_⟩
  intro W pole m₀ m₁ K floor j hr hOuter hDyadic hx hp hK hOut hFloor hHoles hPos hDouble hChains
  have hLpos : 0 < L₀ := zero_lt_one.trans hL₀
  have hOuterPos : 0 < W.outerRadius := (mul_pos hLpos hr).trans_le hOuter
  let height := max 1 (W.center.ofLp (Fin.last n) + W.innerRadius + 1)
  refine ⟨{
    outward := hOut
    floor := floor
    lower := hFloor
    entranceHeight := height
    height_pos := (show (0:ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
    height_above := (lt_add_one _).trans_le (le_max_right _ _)
    survival := q
    survival_lt := hq
    escape := hSurvive W hr hOuter (hHoles W.center hx _ (div_pos hOuterPos hLpos))
    pole_mem := hp
    target_meas := W.measurableSet_innerTarget
    target_inner := W.innerTarget_subset_innerBall hr
    target_exterior := inter_subset_left
    target_pos := (W.planar_innerTarget_eq_ball hOut hFloor).symm ▸ hPos
    doublingConstant := K^j
    doubling_nonneg := pow_nonneg hK _
    doubling := W.outerMass_le_innerTarget hK hOut hFloor hr hDouble hDyadic
    good := W.goodEntry
    good_meas := W.measurableSet_goodEntry
    harnackConstant := (2:ℝ)^(((n+1 : ℕ):ℝ)*m₀)
    harnack_pos := by positivity
    badConstant := Cbad
    bad_nonneg := hCbad.le
    good_bounds := ?_
    bad_bound := hBad W hr hx (fun u hu _ t ht _ ↦ hHoles u hu t ht) },
    rfl, rfl, rfl, rfl⟩
  intro s hs hs₁ z hz hGood E hE _
  obtain ⟨hTo, hFrom⟩ := hChains s hs hs₁ z hz hGood
  exact W.goodEntrance_bounds hs (by linarith) hTo hFrom hE

/-- The outward domains used in the local comparison, with a common
bilateral model bound and a possibly different finite depth. -/
structure OutwardPhaseModels (n : ℕ) (K M ε : ℝ) (D : Set (Ambient (n+1))) : Prop where
  connected : IsConnected D
  upper : upperHalfSpace n ⊆ D
  lower : ∃ floor : ℝ, ∀ z ∈ D, floor ≤ planarHeight z
  localModels : ∀ x ∈ frontier D, ∀ r > 0, ∃ V : Set (Ambient (n+1)),
    UniformPhaseModel V K ∧ BilateralPhaseComparison D V (ball x (M*r)) (ε*r)

private theorem common_ball_membership {E : Type*} [MetricSpace E]
    {D₁ D₂ : Set E} {x z : E} {R : ℝ}
    (hEq : D₁ ∩ ball x R = D₂ ∩ ball x R) (hz : z ∈ ball x R) : z ∈ D₁ ↔ z ∈ D₂ :=
  ⟨fun h ↦ (show z ∈ D₂ ∩ ball x R from hEq ▸ ⟨h, hz⟩).1,
    fun h ↦ (show z ∈ D₁ ∩ ball x R from hEq.symm ▸ ⟨h, hz⟩).1⟩

private theorem exists_uniform_phase_return_data (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L A β H B : ℝ, 1 < L ∧ 0 < A ∧ 0 < β ∧ 0 < H ∧ 0 ≤ B ∧
      ∃ V : ℝ≥0∞,
      ∀ (W : ReturnWindow n), OutwardPhaseModels n K M ε W.domain →
        0 < W.innerRadius → W.outerRadius = L*W.innerRadius → W.center ∈ frontier W.domain →
        ∀ w ∈ ball W.center (W.innerRadius/8),
          ball w ((1/(4*K))*W.innerRadius/8) ⊆ W.domain →
          ∃ d : LocalReturnPowerData W W.innerTarget w A β (1/4),
            d.visitConstant = V ∧ d.harnackConstant = H ∧ d.badConstant = B := by
  let a := 1/(4*K)
  have hKpos := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨Lchain, m₀, m₁, hLchain, _, hm₁, hGeo⟩ :=
    exists_localized_log_harnackChains_of_bilateral_phase_models (n := n+1) hK hM hε hεK
  obtain ⟨Kflux, hKflux, hFlux⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models n hK hM hε hεK
  obtain ⟨L₀, _, q, _, β, B, hβ, hB, hData⟩ :=
    exists_returnPowerData_of_geometry n ha
  let L := max Lchain L₀
  have hL : 1 < L := hLchain.trans_le (le_max_left _ _)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2*L) (by norm_num : (1:ℝ) < 2)
  let A := 1 + m₁*((n+1:ℕ):ℝ)*Real.log 2
  let H := (2:ℝ)^(((n+1:ℕ):ℝ)*m₀)
  have hProduct : 0 ≤ m₁*((n+1:ℕ):ℝ)*Real.log 2 := by positivity
  have hA : 0 < A := by dsimp [A]; linarith only [hProduct]
  let V := (1-q)⁻¹ * ((1-q)⁻¹ * ENNReal.ofReal (Kflux^j))
  refine ⟨L, A, β, H, B, hL, hA, hβ, by dsimp [H]; positivity, hB.le, V, ?_⟩
  intro W hShape hr hOuter hx w hw hFoot
  obtain ⟨floor, hFloor⟩ := hShape.lower
  obtain ⟨hCorks, hChains⟩ := hGeo W.isOpen_domain hShape.localModels
  have hMass (t : ℝ) (ht : 0 < t) :=
    hFlux W.isOpen_domain hShape.connected hShape.upper (H := -floor)
      (by simpa only [neg_neg] using hFloor) hShape.localModels W.center hx t ht
  have hHoles (u : Ambient (n+1)) (hu : u ∈ frontier W.domain) (t : ℝ) (ht : 0 < t) :
      ∃ v, dist v u ≤ t ∧ ball v (a*t) ⊆ W.domainᶜ := by
    obtain ⟨_, v, _, hv⟩ := hCorks u hu t ht
    exact ⟨v, (mem_ball.mp (hv (mem_ball_self (mul_pos ha ht))).2).le,
      hv.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))⟩
  have hPole : w ∈ W.inside := by
    refine ⟨hFoot (mem_ball_self (by positivity)), (ball_subset_ball ?_) hw⟩
    rw [hOuter]
    nlinarith [mul_lt_mul_of_pos_right hL hr]
  have hRadius : Lchain * W.innerRadius ≤ W.outerRadius :=
    hOuter ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hLog : W.LogarithmicChains w m₀ m₁ := by
    intro s hs _ z hz hGood
    exact (hChains W.center hx W.innerRadius hr W.outerRadius hRadius
      w hw hFoot s hs z hz hGood).2.2
  obtain ⟨d, hq, hDoubling, hH, hB⟩ := hData W w
    (m₀ := m₀) (m₁ := m₁) (K := Kflux) (floor := floor) (j := j) hr
    (hOuter ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
    (by rw [hOuter]; nlinarith [mul_lt_mul_of_pos_right hj hr])
    hx hPole hKflux.le hShape.upper hFloor hHoles (hMass _ (half_pos hr)).1
    (fun t ht ↦ (hMass t ht).2) hLog
  exact ⟨d, by simp only [LocalReturnPowerData.visitConstant, hq, hDoubling, V], hH, hB⟩

/-- Uniform phase comparison for two windows in different coordinates.
Each domain is outward in its own coordinates. The local reference
exit laws are identified after transporting the second patch. -/
theorem uniform_phase_return_power_comparison_map (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (W₁ W₂ : ReturnWindow n),
        OutwardPhaseModels n K M ε W₁.domain → OutwardPhaseModels n K M ε W₂.domain →
        0 < W₁.innerRadius → 0 < W₂.innerRadius →
        W₁.outerRadius = L*W₁.innerRadius → W₂.outerRadius = L*W₂.innerRadius →
        W₁.center ∈ frontier W₁.domain → W₂.center ∈ frontier W₂.domain →
        ∀ w₁ ∈ ball W₁.center (W₁.innerRadius/8), ∀ w₂ ∈ ball W₂.center (W₂.innerRadius/8),
          ball w₁ ((1/(4*K))*W₁.innerRadius/8) ⊆ W₁.domain →
          ball w₂ ((1/(4*K))*W₂.innerRadius/8) ⊆ W₂.domain →
          ∀ {f : Ambient (n+1) → Ambient (n+1)}, Measurable f →
          ((harmonicMeasure W₂.inside w₂).restrict W₂.innerTarget).map f =
            (harmonicMeasure W₁.inside w₁).restrict W₁.innerTarget →
          let μ₁ := normalizeOn (planarEntranceMeasure W₁.isOpen_domain) W₁.innerTarget
          let μ₂ := (normalizeOn (planarEntranceMeasure W₂.isOpen_domain) W₂.innerTarget).map f
          MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  obtain ⟨L, A, β, H, B, hL, hA, hβ, hH, hB, V, hData⟩ :=
    exists_uniform_phase_return_data n hK hM hε hεK
  obtain ⟨C, hC, hCompare⟩ := uniform_return_power_comparison_map n hA hβ
    (by norm_num : (0:ℝ) < 1/4) hH hB V
  refine ⟨L, C, β/(A+β), hL, hC, div_pos hβ (add_pos hA hβ),
    (div_lt_one (add_pos hA hβ)).mpr (by linarith), ?_⟩
  intro W₁ W₂ hShape₁ hShape₂ hr₁ hr₂ hOuter₁ hOuter₂ hx₁ hx₂ w₁ hw₁ w₂ hw₂ hFoot₁ hFoot₂ f hf hMap
  obtain ⟨d₁, hv₁, hh₁, hb₁⟩ := hData W₁ hShape₁ hr₁ hOuter₁ hx₁ w₁ hw₁ hFoot₁
  obtain ⟨d₂, hv₂, hh₂, hb₂⟩ := hData W₂ hShape₂ hr₂ hOuter₂ hx₂ w₂ hw₂ hFoot₂
  exact hCompare d₁ d₂ hf hv₁ hv₂ hh₁ hh₂ hb₁ hb₂ hMap

set_option maxHeartbeats 2000000 in
/-- Outward domains with uniform bilateral phase models have uniform
two-sided power comparison on a common inner boundary patch. The
underlying measures are the actual planar Brownian entrance laws. -/
theorem uniform_phase_return_power_comparison (n : ℕ) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) :
    ∃ L C θ : ℝ, 1 < L ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {D₁ D₂ : Set (Ambient (n+1))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂),
        OutwardPhaseModels n K M ε D₁ → OutwardPhaseModels n K M ε D₂ →
        ∀ x ∈ frontier D₁, x ∈ frontier D₂ → ∀ r > 0,
        D₁ ∩ ball x (L*r) = D₂ ∩ ball x (L*r) →
        let F := D₁ᶜ ∩ ball x (r/2)
        let μ₁ := normalizeOn (planarEntranceMeasure hD₁) F
        let μ₂ := normalizeOn (planarEntranceMeasure hD₂) F
        MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  obtain ⟨L, C, θ, hL, hC, hθ, hθ₁, hCompare⟩ :=
    uniform_phase_return_power_comparison_map n hK hM hε hεK
  obtain ⟨_, _, _, _, _, _, hGeo⟩ :=
    exists_localized_log_harnackChains_of_bilateral_phase_models (n := n+1) hK hM hε hεK
  refine ⟨L, C, θ, hL, hC, hθ, hθ₁, ?_⟩
  intro D₁ D₂ hD₁ hD₂ hShape₁ hShape₂ x hx₁ hx₂ r hr hLocal
  let a := 1/(4*K)
  have hKpos := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  let W (D : Set (Ambient (n+1))) (hD : IsOpen D) : ReturnWindow n :=
    ⟨D, hD, x, r, L*r, by simpa using mul_lt_mul_of_pos_right hL hr⟩
  have hBall : ball x (r/8) ⊆ ball x (L*r) :=
    ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hL hr])
  obtain ⟨w, _, hw, _⟩ := (hGeo hD₁ hShape₁.localModels).1 x hx₁ (r/8) (by positivity)
  have hNear : w ∈ ball x (r/8) := (hw (mem_ball_self (mul_pos ha (by positivity)))).2
  have hw₁ : ball w (a*r/8) ⊆ D₁ := by
    rw [mul_div_assoc]
    exact hw.trans inter_subset_left
  have hw₂ : ball w (a*r/8) ⊆ D₂ := by
    intro z hz
    rw [mul_div_assoc] at hz
    exact (common_ball_membership hLocal (hBall (hw hz).2)).mp ((hw hz).1)
  have hTarget : (W D₂ hD₂).innerTarget = (W D₁ hD₁).innerTarget := by
    ext z
    change (z ∈ D₂ᶜ ∧ z ∈ ball x (r/2)) ↔ (z ∈ D₁ᶜ ∧ z ∈ ball x (r/2))
    have hsmall : ball x (r/2) ⊆ ball x (L*r) :=
      ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hL hr])
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨fun h₁ ↦ h ((common_ball_membership hLocal (hsmall hz)).mp h₁), hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨fun h₂ ↦ h ((common_ball_membership hLocal (hsmall hz)).mpr h₂), hz⟩
  have hSame : (W D₁ hD₁).inside = (W D₂ hD₂).inside := hLocal
  have hRef : ((harmonicMeasure (W D₂ hD₂).inside w).restrict (W D₂ hD₂).innerTarget).map id =
      (harmonicMeasure (W D₁ hD₁).inside w).restrict (W D₁ hD₁).innerTarget := by
    rw [Measure.map_id, hTarget, hSame]
  have hh := hCompare (W D₁ hD₁) (W D₂ hD₂) hShape₁ hShape₂ hr hr rfl rfl hx₁ hx₂
    w hNear w hNear hw₁ hw₂ measurable_id hRef
  simp only [Measure.map_id, hTarget] at hh
  dsimp only [W, ReturnWindow.innerTarget] at hh
  exact hh

end

end ABG5
