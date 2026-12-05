module

public import ABG4.RellichWedgeBarrier
public import ABG4.RellichCollarVolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rigid coordinates for physical wedge tube integrals
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function MeasureTheory Metric Set
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Read the complex transverse and real longitudinal coordinates in a
physical affine-isometric chart. -/
def wedgeVolumeChart (e : WedgePoint ≃ᵃⁱ[ℝ] E) : ℂ × ℝ ≃ₜ E :=
  (WithLp.homeomorphProd 2 ℂ ℝ).symm.trans e.toHomeomorph

theorem measurePreserving_wedgeVolumeChart (e : WedgePoint ≃ᵃⁱ[ℝ] E) :
    MeasurePreserving (wedgeVolumeChart e) := by
  have he : MeasurePreserving e := by
    have h := (measurePreserving_add_right (volume : Measure E) (e 0)).comp
      e.linearIsometryEquiv.measurePreserving
    convert h using 1
    funext x
    have hx := e.map_vadd (0 : WedgePoint) x
    simpa only [vadd_eq_add,add_zero,Function.comp_apply] using hx
  exact he.comp (WithLp.volume_preserving_toLp ℂ ℝ)

/-- The tube value estimate in genuine physical coordinates. -/
theorem tendsto_wedge_chart_tube_value_leakage (e : WedgePoint ≃ᵃⁱ[ℝ] E)
    {A R α β C : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hα : 1/2 < α) (hβ : 0 < β)
    {u : E → ℝ} (hu : Continuous u)
    (hU : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ w ∈ closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R,
        (u (e (WithLp.toLp 2 w)))^2 ≤ C * ρ^(2*α) * (w.2)^(2*β-2*α)) :
    Tendsto (fun ρ ↦ (∫ y in wedgeVolumeChart e '' (closedBall (0 : ℂ) (A*ρ) ×ˢ Icc ρ R),
      (u y)^2) / ρ^3) (𝓝[>] 0) (𝓝 0) :=
  tendsto_physical_tube_value_leakage (wedgeVolumeChart e)
    (measurePreserving_wedgeVolumeChart e) hA hR hα hβ hu hU

/-- Exact volume of a capped tube in an affine-isometric chart. -/
theorem volume_real_wedgeVolumeChart_tube (e : WedgePoint ≃ᵃⁱ[ℝ] E)
    {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b) :
    volume.real (wedgeVolumeChart e '' (closedBall (0 : ℂ) r ×ˢ Icc a b)) =
      Real.pi * r^2 * (b-a) := by
  let f := wedgeVolumeChart e
  let T := closedBall (0 : ℂ) r ×ˢ Icc a b
  have hT : f ⁻¹' (f '' T) = T := preimage_image_eq _ f.injective
  have hm := (measurePreserving_wedgeVolumeChart e).measure_preimage_equiv
    (f '' T) (f := f.toMeasurableEquiv)
  change (volume : Measure (ℂ × ℝ)) (f ⁻¹' (f '' T)) = _ at hm
  rw [hT] at hm
  change volume.real (f '' T) = _
  rw [Measure.real,← hm,← Measure.real,Measure.volume_eq_prod,measureReal_prod_prod]
  have hB : (volume : Measure ℂ).real (closedBall (0 : ℂ) r) = Real.pi * r^2 := by
    rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
    simp [mul_comm]
  rw [hB, Real.volume_real_Icc_of_le hab]

/-- A finite covering by rigid tubes of bounded length and radius
proportional to `δ` gives a volume term little-o of `δ`. -/
theorem tendsto_volume_real_div_of_finite_wedge_tube_cover {ι : Type*} [Fintype ι]
    (e : ι → WedgePoint ≃ᵃⁱ[ℝ] E) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    {δ : ℕ → ℝ} (hδpos : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0))
    (S : ℕ → Set E)
    (hCov : ∀ j, S j ⊆ ⋃ i, wedgeVolumeChart (e i) ''
      (closedBall (0 : ℂ) (A * δ j) ×ˢ Icc (-R) R)) :
    Tendsto (fun j ↦ volume.real (S j) / δ j) atTop (𝓝 0) := by
  let T (j : ℕ) (i : ι) := wedgeVolumeChart (e i) ''
    (closedBall (0 : ℂ) (A * δ j) ×ˢ Icc (-R) R)
  let C := (Fintype.card ι : ℝ) * (Real.pi * A^2 * (2*R))
  have hB (j : ℕ) : volume.real (S j) / δ j ≤ C * δ j := by
    have hK : IsCompact (⋃ i, T j i) := isCompact_iUnion fun i ↦
      ((isCompact_closedBall _ _).prod isCompact_Icc).image (wedgeVolumeChart (e i)).continuous
    have hm := (measureReal_mono (hCov j) hK.measure_ne_top).trans
      (measureReal_iUnion_fintype_le (μ := (volume : Measure E)) (T j))
    have hEq (i : ι) : volume.real (T j i) = Real.pi * (A*δ j)^2 * (R-(-R)) :=
      volume_real_wedgeVolumeChart_tube (e i) (mul_nonneg hA (hδpos j).le) (by linarith)
    simp only [hEq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
    refine (div_le_div_of_nonneg_right hm (hδpos j).le).trans_eq ?_
    dsimp [C]
    field_simp
    ring
  exact squeeze_zero (fun j ↦ div_nonneg measureReal_nonneg (hδpos j).le) hB
    (by simpa only [mul_zero] using hδ.const_mul C)

#print axioms measurePreserving_wedgeVolumeChart
#print axioms tendsto_wedge_chart_tube_value_leakage
#print axioms volume_real_wedgeVolumeChart_tube
#print axioms tendsto_volume_real_div_of_finite_wedge_tube_cover

end
end ABG4.Rellich
