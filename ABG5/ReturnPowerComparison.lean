module

public import ABG5.LocalReturnComparison
public import ABG5.EntryComparison

/-!
# Power comparison from Brownian returns

Two planar fluxes can be compared on a common inner target using
one local first-exit law. The inputs are an outer-to-inner mass bound,
a local entrance survival estimate, and pointwise good/bad bounds.
-/

open Harmonic MeasureTheory Metric ProbabilityTheory Set Filter
open scoped ENNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

/-- Restrict to the target and divide by its mass. -/
def normalizeOn {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : Set X) : Measure X :=
  (μ F)⁻¹ • μ.restrict F

theorem normalizeOn_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) (hPos : 0 < μ F) (hFin : μ F < ∞) :
    IsProbabilityMeasure (normalizeOn μ F) := by
  constructor
  rw [normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hPos.ne' hFin.ne]

private theorem normalizeOn_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) {E : Set X} (hE : MeasurableSet E) :
    normalizeOn μ F E = (μ F)⁻¹ * μ (E ∩ F) := by
  rw [normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply hE]

/-- The explicit probabilistic inputs for a comparison with a local
first-exit law. The two scale-dependent estimates concern only the
actual inner-sphere entrance points. -/
structure LocalReturnPowerData {n : ℕ} (W : ReturnWindow n) (F : Set (Ambient (n + 1)))
    (pole : Ambient (n + 1)) (A β cutoff : ℝ) where
  outward : upperHalfSpace n ⊆ W.domain
  floor : ℝ
  lower : ∀ z ∈ W.domain, floor ≤ z.ofLp (Fin.last n)
  entranceHeight : ℝ
  height_pos : 0 < entranceHeight
  height_above : W.center.ofLp (Fin.last n) + W.innerRadius < entranceHeight
  survival : ℝ≥0∞
  survival_lt : survival < 1
  escape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ survival
  pole_mem : pole ∈ W.inside
  target_meas : MeasurableSet F
  target_inner : F ⊆ ball W.center W.innerRadius
  target_exterior : F ⊆ W.domainᶜ
  target_pos : 0 < planarEntranceMeasure W.isOpen_domain F
  doublingConstant : ℝ
  doubling_nonneg : 0 ≤ doublingConstant
  doubling : planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius) ≤
    ENNReal.ofReal doublingConstant * planarEntranceMeasure W.isOpen_domain F
  good : ℝ → Set (Ambient (n + 1))
  good_meas : ∀ s, MeasurableSet (good s)
  harnackConstant : ℝ
  harnack_pos : 0 < harnackConstant
  badConstant : ℝ
  bad_nonneg : 0 ≤ badConstant
  good_bounds : ∀ s, 0 < s → s < cutoff → ∀ z ∈ W.entrySet, z ∈ good s →
    ∀ {E : Set (Ambient (n + 1))}, MeasurableSet E → E ⊆ F →
      ENNReal.ofReal (s ^ A / harnackConstant) * harmonicMeasure W.inside pole E ≤
        harmonicMeasure W.inside z E ∧
      harmonicMeasure W.inside z E ≤
        ENNReal.ofReal (harnackConstant * s ^ (-A)) * harmonicMeasure W.inside pole E
  bad_bound : ∀ s, 0 < s → s < cutoff → ∀ z ∈ W.entrySet, z ∉ good s →
    harmonicMeasure W.inside z F ≤ ENNReal.ofReal (badConstant * s ^ β)

namespace LocalReturnPowerData

variable {n : ℕ} {W : ReturnWindow n} {F : Set (Ambient (n + 1))}
    {pole : Ambient (n + 1)} {A β cutoff : ℝ}

/-- The total visit bound relative to the inner target mass combines
outer-to-inner doubling with two inverse escape factors. -/
def visitConstant (d : LocalReturnPowerData W F pole A β cutoff) : ℝ≥0∞ :=
  (1 - d.survival)⁻¹ * ((1 - d.survival)⁻¹ * ENNReal.ofReal d.doublingConstant)

theorem visitConstant_ne_top (d : LocalReturnPowerData W F pole A β cutoff) :
    d.visitConstant ≠ ∞ := by
  have hInv : (1 - d.survival)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt d.survival_lt).ne'
  exact ENNReal.mul_ne_top hInv (ENNReal.mul_ne_top hInv ENNReal.ofReal_ne_top)

theorem target_lt_top (d : LocalReturnPowerData W F pole A β cutoff) :
    planarEntranceMeasure W.isOpen_domain F < ∞ := by
  let _ := (planarEntranceMeasure_distributionalFlux (H := -d.floor) W.isOpen_domain d.outward
    (by simpa only [neg_neg, planarHeight] using d.lower)).1
  exact (measure_mono (d.target_inner.trans (ball_subset_ball W.radius_lt.le |>.trans
    ball_subset_closedBall))).trans_lt (isCompact_closedBall W.center W.outerRadius).measure_lt_top

private theorem visitMass_le (d : LocalReturnPowerData W F pole A β cutoff) :
    W.visitMeasure (ReturnWindow.elevatedEntrance n d.entranceHeight) univ ≤
      d.visitConstant * planarEntranceMeasure W.isOpen_domain F := by
  calc
    _ ≤ (1 - d.survival)⁻¹ * ((1 - d.survival)⁻¹ *
        planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius)) :=
      W.planar_visitMeasure_univ_le d.outward d.lower d.height_pos d.height_above
        d.survival_lt d.escape
    _ ≤ (1 - d.survival)⁻¹ * ((1 - d.survival)⁻¹ *
        (ENNReal.ofReal d.doublingConstant * planarEntranceMeasure W.isOpen_domain F)) := by
      gcongr
      exact d.doubling
    _ = _ := by simp only [visitConstant, mul_assoc]

theorem normalized_upper (d : LocalReturnPowerData W F pole A β cutoff)
    {s : ℝ} (hs : 0 < s) (hsCut : s < cutoff)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E) :
    (normalizeOn (planarEntranceMeasure W.isOpen_domain) F).real E ≤
      d.visitConstant.toReal *
        (d.harnackConstant * s ^ (-A) *
          ((harmonicMeasure W.inside pole).restrict F).real E + d.badConstant * s ^ β) := by
  let N := planarEntranceMeasure W.isOpen_domain F
  let Q := harmonicMeasure W.inside pole (E ∩ F)
  let hi := ENNReal.ofReal (d.harnackConstant * s ^ (-A)) * Q
  let b := ENNReal.ofReal (d.badConstant * s ^ β)
  have hBounds := W.planar_inner_good_bad_bounds d.outward d.lower d.height_pos d.height_above
    d.survival_lt d.escape (d.good_meas s) (hE.inter d.target_meas) d.target_meas
    (inter_subset_right : E ∩ F ⊆ F) d.target_inner d.target_exterior
    (fun z hz hg ↦ d.good_bounds s hs hsCut z hz hg (hE.inter d.target_meas) inter_subset_right)
    (d.bad_bound s hs hsCut)
  have hMass : planarEntranceMeasure W.isOpen_domain (E ∩ F) ≤
      (hi + b) * (d.visitConstant * N) := hBounds.2.trans (by gcongr; exact d.visitMass_le)
  have hNormalized : normalizeOn (planarEntranceMeasure W.isOpen_domain) F E ≤
      d.visitConstant * (hi + b) := by
    rw [normalizeOn_apply _ _ hE]
    calc
      _ ≤ N⁻¹ * ((hi + b) * (d.visitConstant * N)) := by gcongr
      _ = (N⁻¹ * N) * (d.visitConstant * (hi + b)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel d.target_pos.ne' d.target_lt_top.ne, one_mul]
  have := exitKernel_isMarkov W.isOpen_inside (fun z hz ↦ d.lower z (W.inside_subset hz))
  have hQ : Q ≠ ∞ := measure_ne_top (exitKernel W.isOpen_inside pole) _
  have hHi : hi ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  have hFinite : d.visitConstant * (hi + b) ≠ ∞ :=
    ENNReal.mul_ne_top d.visitConstant_ne_top (ENNReal.add_ne_top.mpr ⟨hHi, ENNReal.ofReal_ne_top⟩)
  have hHi₀ : 0 ≤ d.harnackConstant * s ^ (-A) := mul_nonneg d.harnack_pos.le (Real.rpow_nonneg hs.le _)
  have hBad₀ : 0 ≤ d.badConstant * s ^ β :=
    mul_nonneg d.bad_nonneg (Real.rpow_nonneg hs.le _)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_add hHi ENNReal.ofReal_ne_top,
    hi, b, ENNReal.toReal_ofReal hHi₀, ENNReal.toReal_ofReal hBad₀,
    Q, Measure.restrict_apply hE] using ENNReal.toReal_mono hFinite hNormalized

theorem normalized_lower_at_scale (d : LocalReturnPowerData W F pole A β cutoff)
    {s : ℝ} (hs : 0 < s) (hsCut : s < cutoff)
    (hSmall : ENNReal.ofReal (d.badConstant * s ^ β) * d.visitConstant ≤ 1 / 2)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E) :
    ((s ^ A / d.harnackConstant) / 2) *
      ((harmonicMeasure W.inside pole).restrict F).real E ≤
        (normalizeOn (planarEntranceMeasure W.isOpen_domain) F).real E := by
  let N := planarEntranceMeasure W.isOpen_domain F
  let M := W.visitMeasure (ReturnWindow.elevatedEntrance n d.entranceHeight) univ
  let Q := harmonicMeasure W.inside pole (E ∩ F)
  let lo := ENNReal.ofReal (s ^ A / d.harnackConstant) * Q
  let b := ENNReal.ofReal (d.badConstant * s ^ β)
  have hBounds := W.planar_inner_good_bad_bounds d.outward d.lower d.height_pos d.height_above
    d.survival_lt d.escape (d.good_meas s) (hE.inter d.target_meas) d.target_meas
    (inter_subset_right : E ∩ F ⊆ F) d.target_inner d.target_exterior
    (fun z hz hg ↦ d.good_bounds s hs hsCut z hz hg (hE.inter d.target_meas) inter_subset_right)
    (d.bad_bound s hs hsCut)
  have hBad : b * M ≤ N / 2 := by
    calc
      _ ≤ b * (d.visitConstant * N) := by gcongr; exact d.visitMass_le
      _ = (b * d.visitConstant) * N := by rw [mul_assoc]
      _ ≤ (1 / 2) * N := by gcongr
      _ = _ := by simp [div_eq_mul_inv, mul_comm]
  have hSum : N / 2 + b * M ≤ N :=
    (add_le_add_right hBad (N / 2)).trans_eq (ENNReal.add_halves N)
  have hBadFin : b * M ≠ ∞ := ne_top_of_le_ne_top d.target_lt_top.ne
    ((le_add_self : b * M ≤ N / 2 + b * M).trans hSum)
  have hHalf : N / 2 ≤ N - b * M := ENNReal.le_sub_of_add_le_right hBadFin hSum
  have hTarget : lo * (N / 2) ≤ planarEntranceMeasure W.isOpen_domain (E ∩ F) :=
    (by gcongr : lo * (N / 2) ≤ lo * (N - b * M)).trans hBounds.1
  have hNorm : lo / 2 ≤ normalizeOn (planarEntranceMeasure W.isOpen_domain) F E := by
    rw [normalizeOn_apply _ _ hE]
    calc
      _ = (N⁻¹ * N) * (lo / 2) := by
        rw [ENNReal.inv_mul_cancel d.target_pos.ne' d.target_lt_top.ne, one_mul]
      _ = N⁻¹ * (lo * (N / 2)) := by simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ _ := by gcongr
  have := normalizeOn_isProbabilityMeasure (planarEntranceMeasure W.isOpen_domain) F
    d.target_pos d.target_lt_top
  have hLo : 0 ≤ s ^ A / d.harnackConstant :=
    div_nonneg (Real.rpow_nonneg hs.le _) d.harnack_pos.le
  have hReal : (s ^ A / d.harnackConstant) *
      (((harmonicMeasure W.inside pole).restrict F).real E / 2) ≤
      (normalizeOn (planarEntranceMeasure W.isOpen_domain) F).real E := by
    simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hLo,
      ENNReal.toReal_ofNat, lo, Q, Measure.restrict_apply hE, mul_div_assoc] using
      (ENNReal.toReal_mono (measure_ne_top (normalizeOn (planarEntranceMeasure W.isOpen_domain) F) E) hNorm)
  convert hReal using 1
  ring

private def smallReturnScale (B K β cutoff : ℝ) : ℝ :=
  min (cutoff / 2) ((1 / (2 * (1 + B * K))) ^ β⁻¹)

private theorem smallReturnScale_bounds {B K β cutoff : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hβ : 0 < β) (hc : 0 < cutoff) :
    let s := smallReturnScale B K β cutoff
    0 < s ∧ s < cutoff ∧ B * K * s ^ β ≤ 1 / 2 := by
  let a := 1 / (2 * (1 + B * K))
  let s := min (cutoff / 2) (a ^ β⁻¹)
  have hBK := mul_nonneg hB hK
  have hDenom : 0 < 2 * (1 + B * K) := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := lt_min (half_pos hc) (Real.rpow_pos_of_pos ha _)
  have hscut : s < cutoff := (min_le_left _ _).trans_lt (half_lt_self hc)
  have hPow : s ^ β ≤ a := by
    calc
      _ ≤ (a ^ β⁻¹) ^ β := Real.rpow_le_rpow hs.le (min_le_right _ _) hβ.le
      _ = _ := Real.rpow_inv_rpow ha.le hβ.ne'
  refine ⟨hs, hscut, (mul_le_mul_of_nonneg_left hPow hBK).trans ?_⟩
  dsimp [a]
  rw [mul_one_div]
  exact (div_le_iff₀ hDenom).2 (by ring_nf; linarith)

private theorem normalized_lower_with_fixed_scale (d : LocalReturnPowerData W F pole A β cutoff)
    (hβ : 0 < β) (hc : 0 < cutoff) :
    let s := smallReturnScale d.badConstant d.visitConstant.toReal β cutoff
    let c := s ^ A / d.harnackConstant / 2
    0 < c ∧ ∀ {E : Set (Ambient (n + 1))}, MeasurableSet E →
      c * ((harmonicMeasure W.inside pole).restrict F).real E ≤
        (normalizeOn (planarEntranceMeasure W.isOpen_domain) F).real E := by
  intro s c
  obtain ⟨hs, hsCut, hSmall⟩ := smallReturnScale_bounds d.bad_nonneg
    (ENNReal.toReal_nonneg (a := d.visitConstant)) hβ hc
  have hCoeff : 0 ≤ d.badConstant * s ^ β :=
    mul_nonneg d.bad_nonneg (Real.rpow_nonneg hs.le _)
  have hSmall' : ENNReal.ofReal (d.badConstant * s ^ β) * d.visitConstant ≤ 1 / 2 := by
    have h := ENNReal.ofReal_le_ofReal hSmall
    rw [mul_comm d.badConstant d.visitConstant.toReal, mul_assoc,
      mul_comm d.visitConstant.toReal (d.badConstant * s ^ β), ENNReal.ofReal_mul hCoeff,
      ENNReal.ofReal_toReal d.visitConstant_ne_top] at h
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using h
  refine ⟨div_pos (div_pos (Real.rpow_pos_of_pos hs _) d.harnack_pos) (by norm_num), ?_⟩
  exact d.normalized_lower_at_scale hs hsCut hSmall'

/-- A fixed sufficiently small clearance cutoff gives a linear lower
comparison with the local reference law. -/
theorem exists_normalized_lower (d : LocalReturnPowerData W F pole A β cutoff)
    (hβ : 0 < β) (hc : 0 < cutoff) :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Set (Ambient (n + 1))}, MeasurableSet E →
      c * ((harmonicMeasure W.inside pole).restrict F).real E ≤
        (normalizeOn (planarEntranceMeasure W.isOpen_domain) F).real E :=
  ⟨_, d.normalized_lower_with_fixed_scale hβ hc⟩

end LocalReturnPowerData

private theorem optimize_return_scale {m p C A β cutoff : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff)
    (h : ∀ s, 0 < s → s < cutoff → m ≤ C * (s ^ (-A) * p + s ^ β)) :
    m ≤ C * ((cutoff / 2) ^ (-A) + (cutoff / 2) ^ β) * p ^ (β / (A + β)) := by
  have hSum : 0 < A + β := add_pos hA hβ
  rcases hp₀.eq_or_lt with hp | hp
  · rw [← hp, Real.zero_rpow (div_pos hβ hSum).ne', mul_zero]
    have hCont : Continuous (fun s : ℝ ↦ C * s ^ β) :=
      continuous_const.mul (Real.continuous_rpow_const hβ.le)
    have hLimit : Tendsto (fun s : ℝ ↦ C * s ^ β) (𝓝[>] 0) (𝓝 0) := by
      have hlim := (hCont.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
      change Tendsto (fun s : ℝ ↦ C * s ^ β) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ β)) at hlim
      simpa [Real.zero_rpow hβ.ne'] using hlim
    apply ge_of_tendsto hLimit
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), nhdsWithin_le_nhds (Iio_mem_nhds hc)]
      with s hs hsc
    simpa [← hp] using h s hs hsc
  let e := 1 / (A + β)
  let d := cutoff / 2
  let s := d * p ^ e
  have hd : 0 < d := half_pos hc
  have hExp : 0 < e := one_div_pos.mpr hSum
  have hs : 0 < s := mul_pos hd (Real.rpow_pos_of_pos hp _)
  have hsCut : s < cutoff := by
    have hPow : p ^ e ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hp.le hp₁ hExp.le
    exact (mul_le_of_le_one_right hd.le hPow).trans_lt (half_lt_self hc)
  have hLeft : e * (-A) + 1 = β / (A + β) := by
    dsimp [e]
    field_simp
    ring
  have hRight : e * β = β / (A + β) := by dsimp [e]; ring
  have hPow : p ^ (e * (-A)) * p = p ^ (β / (A + β)) := by
    calc
      _ = p ^ (e * (-A)) * p ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp, hLeft]
  calc
    m ≤ C * (s ^ (-A) * p + s ^ β) := h s hs hsCut
    _ = _ := by
      dsimp only [s]
      rw [Real.mul_rpow hd.le (Real.rpow_nonneg hp.le _),
        Real.mul_rpow hd.le (Real.rpow_nonneg hp.le _),
        ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, mul_assoc, hPow, hRight]
      dsimp [d]
      ring

namespace LocalReturnPowerData

variable {n : ℕ} {W : ReturnWindow n} {F : Set (Ambient (n + 1))}
    {pole : Ambient (n + 1)} {A β cutoff : ℝ}

private theorem normalized_power_upper_with_fixed_constant (d : LocalReturnPowerData W F pole A β cutoff)
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff) :
    let K := d.visitConstant.toReal * max d.harnackConstant d.badConstant
    let C := K * ((cutoff / 2) ^ (-A) + (cutoff / 2) ^ β)
    0 ≤ C ∧ MeasurePowerBound (normalizeOn (planarEntranceMeasure W.isOpen_domain) F)
        ((harmonicMeasure W.inside pole).restrict F) C (β / (A + β)) := by
  intro K C
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg
    (d.harnack_pos.le.trans (le_max_left _ _))
  refine ⟨by dsimp [C]; positivity, ?_⟩
  intro E hE
  have hKernel := exitKernel_isMarkov W.isOpen_inside (fun z hz ↦ d.lower z (W.inside_subset hz))
  have : IsProbabilityMeasure (harmonicMeasure W.inside pole) := hKernel.isProbabilityMeasure pole
  have hRef₁ : ((harmonicMeasure W.inside pole).restrict F).real E ≤ 1 := by
    rw [measureReal_restrict_apply hE]
    exact measureReal_le_one
  refine optimize_return_scale ENNReal.toReal_nonneg hRef₁ hA hβ hc ?_
  intro s hs hsCut
  apply (d.normalized_upper hs hsCut hE).trans
  calc
    _ ≤ d.visitConstant.toReal *
          (max d.harnackConstant d.badConstant * s ^ (-A) *
            ((harmonicMeasure W.inside pole).restrict F).real E +
          max d.harnackConstant d.badConstant * s ^ β) := by
      gcongr <;> first
      | exact le_max_left _ _
      | exact le_max_right _ _
    _ = _ := by dsimp [K]; ring

/-- The normalized planar flux has a power upper comparison with the
restriction of the local law to the target. -/
theorem exists_normalized_power_upper (d : LocalReturnPowerData W F pole A β cutoff)
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ MeasurePowerBound (normalizeOn (planarEntranceMeasure W.isOpen_domain) F)
      ((harmonicMeasure W.inside pole).restrict F) C (β / (A + β)) :=
  ⟨_, d.normalized_power_upper_with_fixed_constant hA hβ hc⟩

private theorem exists_reference_linear_bound (d : LocalReturnPowerData W F pole A β cutoff)
    (hβ : 0 < β) (hc : 0 < cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧
      MeasurePowerBound ((harmonicMeasure W.inside pole).restrict F)
        (normalizeOn (planarEntranceMeasure W.isOpen_domain) F) C 1 := by
  obtain ⟨c, hcPos, hLower⟩ := d.exists_normalized_lower hβ hc
  refine ⟨c⁻¹, inv_nonneg.mpr hcPos.le, ?_⟩
  intro E hE
  simpa only [Real.rpow_one, div_eq_inv_mul] using
    (le_div_iff₀ hcPos).mpr (by simpa only [mul_comm] using hLower hE)

end LocalReturnPowerData

/-- For two outward domains with a common local window and a common
reference pole, the normalized planar fluxes on the inner target satisfy
a two-way power comparison. The pointwise hypotheses are the good and bad
entrance bounds in `LocalReturnPowerData`. -/
theorem return_power_comparison {n : ℕ} {W₁ W₂ : ReturnWindow n}
    {F : Set (Ambient (n + 1))} {pole : Ambient (n + 1)} {A β cutoff : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff)
    (d₁ : LocalReturnPowerData W₁ F pole A β cutoff)
    (d₂ : LocalReturnPowerData W₂ F pole A β cutoff)
    (hCommon : W₁.inside = W₂.inside) :
    let μ₁ := normalizeOn (planarEntranceMeasure W₁.isOpen_domain) F
    let μ₂ := normalizeOn (planarEntranceMeasure W₂.isOpen_domain) F
    ∃ C : ℝ, 0 ≤ C ∧ 0 < β / (A + β) ∧ β / (A + β) < 1 ∧
      MeasurePowerBound μ₁ μ₂ C (β / (A + β)) ∧
      MeasurePowerBound μ₂ μ₁ C (β / (A + β)) := by
  dsimp only
  let θ := β / (A + β)
  have hθ : 0 < θ := div_pos hβ (add_pos hA hβ)
  have hθ₁ : θ < 1 := (div_lt_one (add_pos hA hβ)).mpr (by linarith)
  obtain ⟨U₁, hU₁, hUpper₁⟩ := d₁.exists_normalized_power_upper hA hβ hc
  obtain ⟨U₂, hU₂, hUpper₂⟩ := d₂.exists_normalized_power_upper hA hβ hc
  obtain ⟨L₁, hL₁, hLower₁⟩ := d₁.exists_reference_linear_bound hβ hc
  obtain ⟨L₂, hL₂, hLower₂⟩ := d₂.exists_reference_linear_bound hβ hc
  have hRef : (harmonicMeasure W₁.inside pole).restrict F =
      (harmonicMeasure W₂.inside pole).restrict F := by rw [hCommon]
  rw [← hRef] at hUpper₂ hLower₂
  have hOne := hUpper₁.trans hLower₂ hU₁ hL₂ hθ.le
  have hTwo := hUpper₂.trans hLower₁ hU₂ hL₁ hθ.le
  let C := max (U₁ * L₂ ^ θ) (U₂ * L₁ ^ θ)
  have hC : 0 ≤ C := (mul_nonneg hU₁ (Real.rpow_nonneg hL₂ _)).trans (le_max_left _ _)
  refine ⟨C, hC, hθ, hθ₁, ?_, ?_⟩
  · intro E hE
    have h := hOne E hE
    simp only [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  · intro E hE
    have h := hTwo E hE
    simp only [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- Return comparison with the second window expressed in the first
window's coordinates. The reference exit laws identify the two patches. -/
theorem uniform_return_power_comparison_map (n : ℕ) {A β cutoff H B : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff) (hH : 0 < H) (hB : 0 ≤ B)
    (V : ℝ≥0∞) :
    let θ := β / (A + β)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W₁ W₂ : ReturnWindow n} {F₁ F₂ : Set (Ambient (n+1))}
        {pole₁ pole₂ : Ambient (n+1)}
        (d₁ : LocalReturnPowerData W₁ F₁ pole₁ A β cutoff)
        (d₂ : LocalReturnPowerData W₂ F₂ pole₂ A β cutoff)
        {f : Ambient (n+1) → Ambient (n+1)}, Measurable f →
        d₁.visitConstant = V → d₂.visitConstant = V →
        d₁.harnackConstant = H → d₂.harnackConstant = H →
        d₁.badConstant = B → d₂.badConstant = B →
        ((harmonicMeasure W₂.inside pole₂).restrict F₂).map f =
          (harmonicMeasure W₁.inside pole₁).restrict F₁ →
        let μ₁ := normalizeOn (planarEntranceMeasure W₁.isOpen_domain) F₁
        let μ₂ := (normalizeOn (planarEntranceMeasure W₂.isOpen_domain) F₂).map f
        MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  intro θ
  let s := LocalReturnPowerData.smallReturnScale B V.toReal β cutoff
  let c := s^A/H/2
  let U := V.toReal * max H B * ((cutoff/2)^(-A) + (cutoff/2)^β)
  have hs : 0 < s :=
    (LocalReturnPowerData.smallReturnScale_bounds hB ENNReal.toReal_nonneg hβ hc).1
  have hc₀ : 0 < c := div_pos (div_pos (Real.rpow_pos_of_pos hs _) hH) (by norm_num)
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hH.le.trans (le_max_left _ _))) (by positivity)
  have hOne {W : ReturnWindow n} {F : Set (Ambient (n+1))} {pole : Ambient (n+1)}
      (d : LocalReturnPowerData W F pole A β cutoff) (hv : d.visitConstant = V)
      (hh : d.harnackConstant = H) (hb : d.badConstant = B) :
      let μ := normalizeOn (planarEntranceMeasure W.isOpen_domain) F
      let ρ := (harmonicMeasure W.inside pole).restrict F
      MeasurePowerBound μ ρ U θ ∧ MeasurePowerBound ρ μ c⁻¹ 1 := by
    have hUpper := d.normalized_power_upper_with_fixed_constant hA hβ hc
    have hLower := d.normalized_lower_with_fixed_scale hβ hc
    dsimp only at hUpper hLower ⊢
    rw [hv, hh, hb] at hUpper hLower
    refine ⟨hUpper.2, ?_⟩
    intro E hE
    simpa only [Real.rpow_one, div_eq_inv_mul] using
      (le_div_iff₀ hc₀).mpr (by simpa only [mul_comm] using hLower.2 hE)
  refine ⟨U * c⁻¹ ^ θ, mul_nonneg hU (Real.rpow_nonneg (inv_nonneg.mpr hc₀.le) _), ?_⟩
  intro W₁ W₂ F₁ F₂ pole₁ pole₂ d₁ d₂ f hf hv₁ hv₂ hh₁ hh₂ hb₁ hb₂ hCommon
  obtain ⟨hU₁, hL₁⟩ := hOne d₁ hv₁ hh₁ hb₁
  obtain ⟨hU₂', hL₂'⟩ := hOne d₂ hv₂ hh₂ hb₂
  have hU₂ := hU₂'.map hf
  have hL₂ := hL₂'.map hf
  rw [hCommon] at hU₂ hL₂
  have hθ : 0 ≤ θ := (div_pos hβ (add_pos hA hβ)).le
  simpa only [one_mul] using
    And.intro (hU₁.trans hL₂ hU (inv_nonneg.mpr hc₀.le) hθ)
      (hU₂.trans hL₁ hU (inv_nonneg.mpr hc₀.le) hθ)

/-- The same-window comparison is uniform over the domain pair. -/
theorem uniform_return_power_comparison (n : ℕ) {A β cutoff H B : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hc : 0 < cutoff) (hH : 0 < H) (hB : 0 ≤ B)
    (V : ℝ≥0∞) :
    let θ := β / (A + β)
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W₁ W₂ : ReturnWindow n} {F : Set (Ambient (n+1))} {pole : Ambient (n+1)}
        (d₁ : LocalReturnPowerData W₁ F pole A β cutoff)
        (d₂ : LocalReturnPowerData W₂ F pole A β cutoff),
        d₁.visitConstant = V → d₂.visitConstant = V →
        d₁.harnackConstant = H → d₂.harnackConstant = H →
        d₁.badConstant = B → d₂.badConstant = B → W₁.inside = W₂.inside →
        let μ₁ := normalizeOn (planarEntranceMeasure W₁.isOpen_domain) F
        let μ₂ := normalizeOn (planarEntranceMeasure W₂.isOpen_domain) F
        MeasurePowerBound μ₁ μ₂ C θ ∧ MeasurePowerBound μ₂ μ₁ C θ := by
  obtain ⟨C, hC, hCompare⟩ := uniform_return_power_comparison_map n hA hβ hc hH hB V
  refine ⟨C, hC, ?_⟩
  intro W₁ W₂ F pole d₁ d₂ hv₁ hv₂ hh₁ hh₂ hb₁ hb₂ hSame
  have hRef : ((harmonicMeasure W₂.inside pole).restrict F).map id =
      (harmonicMeasure W₁.inside pole).restrict F := by rw [Measure.map_id, hSame]
  simpa only [Measure.map_id] using hCompare d₁ d₂ measurable_id hv₁ hv₂ hh₁ hh₂ hb₁ hb₂ hRef

section RetainedCover

variable {X : Type*} [MeasurableSpace X]

/-- A power bound for normalized restrictions gives an unnormalized bound
on every measurable part of the patch, with the patch mass factors explicit. -/
theorem measureReal_le_of_normalizeOn_power {μ ν : Measure X} {F E : Set X}
    (hE : MeasurableSet E) (hSub : E ⊆ F)
    (hμ₀ : 0 < μ F) (hμ₁ : μ F < ∞) (hν₀ : 0 < ν F) (hν₁ : ν F < ∞)
    {C θ : ℝ} (h : MeasurePowerBound (normalizeOn μ F) (normalizeOn ν F) C θ) :
    μ.real E ≤ (μ.real F * C * (ν.real F)⁻¹ ^ θ) * (ν.real E) ^ θ := by
  have hμ : 0 < μ.real F := ENNReal.toReal_pos hμ₀.ne' hμ₁.ne
  have hν : 0 < ν.real F := ENNReal.toReal_pos hν₀.ne' hν₁.ne
  have hMass := h E hE
  rw [measureReal_def, measureReal_def, normalizeOn_apply _ _ hE, normalizeOn_apply _ _ hE,
    inter_eq_left.mpr hSub, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv] at hMass
  change (μ.real F)⁻¹ * μ.real E ≤ C * ((ν.real F)⁻¹ * ν.real E) ^ θ at hMass
  rw [mul_comm (μ.real F)⁻¹ (μ.real E), ← div_eq_mul_inv] at hMass
  have hνE : 0 ≤ ν.real E := ENNReal.toReal_nonneg
  calc
    μ.real E ≤ (C * ((ν.real F)⁻¹ * ν.real E) ^ θ) * μ.real F :=
      (div_le_iff₀ hμ).mp hMass
    _ = _ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hν.le) hνE]
      ring

/-- Countable covers transfer power bounds on retained pieces when their
unnormalized coefficients have summable total. A finite cover is included
by using empty patches past its last index. -/
theorem measureReal_le_of_countable_power_cover {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    {E : Set X} (hE : MeasurableSet E) (U : ℕ → Set X) (hU : ∀ j, MeasurableSet (U j))
    (hCover : E ⊆ ⋃ j, U j) (coeff : ℕ → ℝ) (hCoeff : ∀ j, 0 ≤ coeff j)
    (hSum : ∑' j, ENNReal.ofReal (coeff j) ≤ ENNReal.ofReal K)
    (hLocal : ∀ j, ∀ {S : Set X}, MeasurableSet S → S ⊆ U j →
      μ.real S ≤ coeff j * (ν.real S) ^ θ) :
    μ.real E ≤ K * (ν.real E) ^ θ := by
  let α := (ν.real E) ^ θ
  have hα : 0 ≤ (ν E).toReal ^ θ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hUnion : E ⊆ ⋃ j, E ∩ U j := by
    rw [← inter_iUnion]
    exact subset_inter (Subset.rfl) hCover
  have hPiece (j : ℕ) : μ (E ∩ U j) ≤ ENNReal.ofReal (coeff j) * ENNReal.ofReal α := by
    have hPiece' : μ.real (E ∩ U j) ≤ coeff j * α :=
      (hLocal j (hE.inter (hU j)) inter_subset_right).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
          (measureReal_mono inter_subset_left) hθ) (hCoeff j))
    have h := ENNReal.ofReal_le_ofReal hPiece'
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_mul (hCoeff j)] using h
  have hAll : μ E ≤ ENNReal.ofReal K * ENNReal.ofReal α := by
    calc
      _ ≤ μ (⋃ j, E ∩ U j) := measure_mono hUnion
      _ ≤ ∑' j, μ (E ∩ U j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (coeff j) * ENNReal.ofReal α := tsum_le_tsum hPiece
      _ = (∑' j, ENNReal.ofReal (coeff j)) * ENNReal.ofReal α := ENNReal.tsum_mul_right
      _ ≤ _ := by gcongr
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_ofReal hα, α] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hAll

/-- A countable retained cover with controlled total comparison coefficient,
and a power-small wall strip, give a power comparison for the root laws.
The exponent includes both the local comparison and the wall-strip loss. -/
theorem measurePowerBound_of_return_wall_cover {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ C A β cutoff : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hA : 0 < A) (hβ : 0 < β)
    (hc : 0 < cutoff) (wall : ℝ → Set X) (U : ℝ → ℕ → Set X)
    (coeff : ℝ → ℕ → ℝ) (hWall : ∀ s, MeasurableSet (wall s))
    (hU : ∀ s j, MeasurableSet (U s j))
    (hCover : ∀ s, 0 < s → s < cutoff → (wall s)ᶜ ⊆ ⋃ j, U s j)
    (hCoeff : ∀ s j, 0 ≤ coeff s j)
    (hSum : ∀ s, 0 < s → s < cutoff →
      ∑' j, ENNReal.ofReal (coeff s j) ≤ ENNReal.ofReal (C * s ^ (-A)))
    (hLocal : ∀ s, 0 < s → s < cutoff → ∀ j, ∀ {S : Set X}, MeasurableSet S → S ⊆ U s j →
      μ.real S ≤ coeff s j * (ν.real S) ^ θ)
    (hTail : ∀ s, 0 < s → s < cutoff → μ.real (wall s) ≤ C * s ^ β) :
    MeasurePowerBound μ ν (C * ((cutoff / 2) ^ (-A) + (cutoff / 2) ^ β))
      (θ * (β / (A + β))) := by
  intro E hE
  have hνE : 0 ≤ ν.real E := ENNReal.toReal_nonneg
  have hBase : (ν.real E) ^ θ ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hνE measureReal_le_one hθ.le
  rw [Real.rpow_mul hνE]
  refine optimize_return_scale (Real.rpow_nonneg ENNReal.toReal_nonneg _) hBase hA hβ hc ?_
  intro s hs hsCut
  let good := E \ wall s
  have hGood : μ.real good ≤ (C * s ^ (-A)) * (ν.real good) ^ θ :=
    measureReal_le_of_countable_power_cover hθ.le (mul_nonneg hC (Real.rpow_nonneg hs.le _))
      (hE.diff (hWall s)) (U s) (hU s) ((sdiff_subset_compl _ _).trans (hCover s hs hsCut))
      (coeff s) (hCoeff s) (hSum s hs hsCut) (hLocal s hs hsCut)
  have hGood' : μ.real good ≤ (C * s ^ (-A)) * (ν.real E) ^ θ :=
    hGood.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono sdiff_subset) hθ.le)
      (mul_nonneg hC (Real.rpow_nonneg hs.le _)))
  have hSub : E ⊆ good ∪ wall s := fun z hz ↦ by
    by_cases hw : z ∈ wall s
    · exact Or.inr hw
    · exact Or.inl ⟨hz, hw⟩
  calc
    μ.real E ≤ μ.real good + μ.real (wall s) :=
      (measureReal_mono hSub).trans (measureReal_union_le _ _)
    _ ≤ (C * s ^ (-A)) * (ν.real E) ^ θ + C * s ^ β :=
      add_le_add hGood' (hTail s hs hsCut)
    _ = _ := by ring

end RetainedCover

end

end ABG5
