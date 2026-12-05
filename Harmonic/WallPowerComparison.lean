module

public import Harmonic.PowerRelativeInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

/-!
# Normalized restrictions and retained wall covers

The normalization, conversion of local power estimates, and optimization of
the wall scale adapt the corresponding proofs in
`abg5-growing-wolff-excess-lean/ABG5/ReturnPowerComparison.lean`
(SHA-256 `b21278cf448cc310941ac822bd5334d2ad6dc294c2e36ef5f18d3a2f6627302e`).
-/

@[expose] public section

namespace Harmonic

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

/-- Restrict a measure to a measurable aperture and normalize by its mass. -/
noncomputable def normalizeOn {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) : Measure X :=
  (μ F)⁻¹ • μ.restrict F

theorem normalizeOn_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) {E : Set X} (hE : MeasurableSet E) :
    normalizeOn μ F E = (μ F)⁻¹ * μ (E ∩ F) := by
  rw [normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply hE]

theorem normalizeOn_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) (hPos : μ F ≠ 0) (hFin : μ F ≠ ∞) :
    IsProbabilityMeasure (normalizeOn μ F) := by
  constructor
  rw [normalizeOn_apply _ _ MeasurableSet.univ, univ_inter, ENNReal.inv_mul_cancel hPos hFin]

theorem normalizeOn_real {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Set X) {E : Set X} (hE : MeasurableSet E) :
    (normalizeOn μ F).real E = μ.real (E ∩ F) / μ.real F := by
  simp only [measureReal_def, normalizeOn_apply μ F hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

theorem normalizeOn_congr_restrict {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {F G : Set X} (h : μ.restrict F = ν.restrict G) :
    normalizeOn μ F = normalizeOn ν G := by
  have hm : μ F = ν G := by simpa only [Measure.restrict_apply_univ] using
    (congrArg (fun ρ : Measure X => ρ univ) h)
  simp only [normalizeOn, hm, h]

theorem normalizeOn_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (F : Set X) :
    normalizeOn (c • μ) F = normalizeOn μ F := by
  rw [normalizeOn, normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_smul,
    smul_smul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_assoc, mul_comm (μ F)⁻¹ c, ← mul_assoc,
    ENNReal.inv_mul_cancel hc hc', one_mul]

theorem normalizeOn_nested {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : Set X} (hG : MeasurableSet G) (hF₀ : μ F ≠ 0) (hF₁ : μ F ≠ ∞) :
    normalizeOn (normalizeOn μ F) G = normalizeOn μ (G ∩ F) := by
  change normalizeOn ((μ F)⁻¹ • μ.restrict F) G = _
  rw [normalizeOn_smul (ENNReal.inv_ne_zero.mpr hF₁) (ENNReal.inv_ne_top.mpr hF₀)]
  apply normalizeOn_congr_restrict
  exact Measure.restrict_restrict hG

theorem normalizeOn_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {F : Set X} (hF : MeasurableSet F) :
    (normalizeOn μ F).map e = normalizeOn (μ.map e) (e '' F) := by
  rw [normalizeOn, normalizeOn, Measure.map_smul _ e.measurable.aemeasurable,
    Measure.map_apply e.measurable (e.measurableSet_image.mpr hF), preimage_image_eq _ e.injective,
    Measure.restrict_map e.measurable (e.measurableSet_image.mpr hF), preimage_image_eq _ e.injective]

/-- Undo the normalization on a small retained patch. Its reference mass
is the only negative-power loss. -/
theorem measureReal_le_of_normalizeOn_power {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {F E : Set X} (hE : MeasurableSet E) (hSub : E ⊆ F)
    (hμ₀ : 0 < μ F) (hμ₁ : μ F < ∞) (hν₀ : 0 < ν F) (hν₁ : ν F < ∞)
    {C θ : ℝ} (h : MeasurePowerBound (normalizeOn μ F) (normalizeOn ν F) C θ) :
    μ.real E ≤ (μ.real F * C * (ν.real F)⁻¹ ^ θ) * (ν.real E) ^ θ := by
  have hμ : 0 < μ.real F := ENNReal.toReal_pos hμ₀.ne' hμ₁.ne
  have hν : 0 < ν.real F := ENNReal.toReal_pos hν₀.ne' hν₁.ne
  have hMass := h E hE
  rw [normalizeOn_real μ F hE, normalizeOn_real ν F hE,
    inter_eq_left.mpr hSub] at hMass
  calc
    μ.real E ≤ (C * (ν.real E / ν.real F) ^ θ) * μ.real F :=
      (div_le_iff₀ hμ).mp hMass
    _ = _ := by
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hν.le)
        (show 0 ≤ ν.real E from ENNReal.toReal_nonneg)]
      ring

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

/-- A finite retained cover gives a uniform global power bound once its
size and the inverse mass of each local reference patch have polynomial
bounds. Each local power comparison is between actual normalized patches. -/
theorem measurePowerBound_of_finite_wall_cover {X ι : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (wall : ℝ → Set X) (patch : ℝ → ι → Set X) (centers : ℝ → Finset ι)
    {C₀ C₁ N c a b θ β cutoff : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 ≤ b) (hθ : 0 < θ) (hβ : 0 < β) (hCut : 0 < cutoff)
    (hWall : ∀ s, MeasurableSet (wall s))
    (hCover : ∀ s, 0 < s → s < cutoff → (wall s)ᶜ ⊆ ⋃ i ∈ centers s, patch s i)
    (hCount : ∀ s, 0 < s → s < cutoff → ((centers s).card : ℝ) ≤ N * s ^ (-a))
    (hPatch : ∀ s i, MeasurableSet (patch s i))
    (hMass : ∀ s, 0 < s → s < cutoff → ∀ i ∈ centers s,
      0 < μ.real (patch s i) ∧ c * s ^ b ≤ ν.real (patch s i))
    (hLocal : ∀ s, 0 < s → s < cutoff → ∀ i ∈ centers s,
      MeasurePowerBound (normalizeOn μ (patch s i)) (normalizeOn ν (patch s i)) C₀ θ)
    (hTail : ∀ s, 0 < s → s < cutoff → μ.real (wall s) ≤ C₁ * s ^ β) :
    let A := a + b * θ
    let C := max (N * C₀ * c ^ (-θ)) C₁
    MeasurePowerBound μ ν (C * ((cutoff/2)^(-A) + (cutoff/2)^β)) (θ * (β/(A+β))) := by
  intro A C E hE
  have hA : 0 < A := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hθ.le)
  have hνE : 0 ≤ ν.real E := ENNReal.toReal_nonneg
  have hBase : (ν.real E) ^ θ ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hνE measureReal_le_one hθ.le
  rw [Real.rpow_mul hνE]
  refine optimize_return_scale (Real.rpow_nonneg hνE _) hBase hA hβ hCut ?_
  intro s hs hsc
  let good := E \ wall s
  let coefficient := C₀ * c ^ (-θ) * s ^ (-(b * θ))
  have hCoef : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  have hPiece (i : ι) (hi : i ∈ centers s) :
      μ.real (good ∩ patch s i) ≤ coefficient * (ν.real E) ^ θ := by
    let F := patch s i
    have hνPos : 0 < ν.real F := (mul_pos hc (Real.rpow_pos_of_pos hs _)).trans_le
      (hMass s hs hsc i hi).2
    have hx := measureReal_le_of_normalizeOn_power
      ((hE.diff (hWall s)).inter (hPatch s i)) inter_subset_right
      (ENNReal.toReal_pos_iff.mp (hMass s hs hsc i hi).1).1 (measure_lt_top _ _)
      (ENNReal.toReal_pos_iff.mp hνPos).1 (measure_lt_top _ _) (hLocal s hs hsc i hi)
    have hInv :
        (ν.real F)⁻¹ ^ θ ≤ c ^ (-θ) * s ^ (-(b * θ)) := by
      have hcs : 0 < c * s ^ b := mul_pos hc (Real.rpow_pos_of_pos hs _)
      calc
        _ ≤ (c * s ^ b)⁻¹ ^ θ := Real.rpow_le_rpow (inv_nonneg.mpr hνPos.le)
          (by simpa only [one_div] using one_div_le_one_div_of_le hcs (hMass s hs hsc i hi).2) hθ.le
        _ = _ := by rw [Real.inv_rpow hcs.le, ← Real.rpow_neg hcs.le,
          Real.mul_rpow hc.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le, mul_neg]
    have hLocalCoeff : μ.real F * C₀ * (ν.real F)⁻¹ ^ θ ≤ coefficient := by
      calc
        _ ≤ (1 * C₀) * (c ^ (-θ) * s ^ (-(b * θ))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right measureReal_le_one hC₀) hInv
            (Real.rpow_nonneg (inv_nonneg.mpr hνPos.le) _) (by positivity)
        _ = coefficient := by dsimp [coefficient]; ring
    exact hx.trans (mul_le_mul hLocalCoeff (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (measureReal_mono (inter_subset_left.trans sdiff_subset)) hθ.le)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) hCoef)
  have hsub : good ⊆ ⋃ i ∈ centers s, good ∩ patch s i := by
    intro z hz
    obtain ⟨i, hi, hzPatch⟩ := mem_iUnion₂.mp (hCover s hs hsc hz.2)
    exact mem_iUnion₂.mpr ⟨i, hi, hz, hzPatch⟩
  have hGood : μ.real good ≤ (N * C₀ * c ^ (-θ)) * s ^ (-A) * (ν.real E) ^ θ := by
    calc
      _ ≤ ∑ i ∈ centers s, μ.real (good ∩ patch s i) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ centers s, coefficient * (ν.real E) ^ θ := sum_le_sum hPiece
      _ = ((centers s).card : ℝ) * (coefficient * (ν.real E) ^ θ) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ (N * s ^ (-a)) * (coefficient * (ν.real E) ^ θ) :=
        mul_le_mul_of_nonneg_right (hCount s hs hsc) (mul_nonneg hCoef (Real.rpow_nonneg hνE _))
      _ = _ := by
        dsimp [A, coefficient]
        rw [neg_add, Real.rpow_add hs]
        ring
  have hEcover : E ⊆ good ∪ wall s := fun z hz => by
    by_cases h : z ∈ wall s
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  calc
    _ ≤ μ.real good + μ.real (wall s) :=
      (measureReal_mono hEcover).trans (measureReal_union_le _ _)
    _ ≤ C * s ^ (-A) * (ν.real E) ^ θ + C * s ^ β := add_le_add
      (hGood.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _))
        (Real.rpow_nonneg hνE _)))
      ((hTail s hs hsc).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le _)))
    _ = _ := by ring

end Harmonic
