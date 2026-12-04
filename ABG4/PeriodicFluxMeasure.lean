module

public import ABG4.PeriodicGenerator
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace ABG4.Periodic

open MeasureTheory Set
open scoped ENNReal

/-- The phase map of the horizontal coordinates in the physical plane. -/
noncomputable def horizontalPhase (x : Phase) : Phase :=
  (x.1, -x.1 / 2 + Real.sqrt 3 * x.2 / 2)

theorem phase_eq_horizontalPhase (x : Space) :
    phase x = horizontalPhase (x 0, x 1) := rfl

theorem continuous_horizontalPhase : Continuous horizontalPhase := by
  unfold horizontalPhase
  fun_prop

/-- The closed reciprocal phase cell. -/
noncomputable def phasePeriodSquare : Set Phase :=
  Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)

/-- The horizontal projection of the physical period cell. -/
noncomputable def physicalPeriodCell : Set Phase :=
  horizontalPhase ⁻¹' phasePeriodSquare

/-- The average with respect to planar Lebesgue measure on the physical period cell. -/
noncomputable def physicalPeriodAverage (F : Phase → ℝ) : ℝ :=
  (∫ x in physicalPeriodCell, F x) / volume.real physicalPeriodCell

private theorem phasePeriodSquare_measurable : MeasurableSet phasePeriodSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem phasePeriodSquare_volume :
    volume phasePeriodSquare = ENNReal.ofReal ((2 * Real.pi)^2) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) phasePeriodSquare = _
  simp only [phasePeriodSquare, Measure.prod_prod, Real.volume_Icc, sub_zero]
  rw [pow_two, ENNReal.ofReal_mul Real.two_pi_pos.le]

private theorem horizontalPhase_map_volume :
    Measure.map horizontalPhase volume =
      ENNReal.ofReal (2 / Real.sqrt 3) • (volume : Measure Phase) := by
  let a : ℝ := Real.sqrt 3 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hg : Measurable (Function.uncurry fun x y : ℝ => -x / 2 + a * y) := by
    unfold Function.uncurry
    fun_prop
  have H := (MeasurePreserving.id (volume : Measure ℝ)).skew_product hg
    (Filter.Eventually.of_forall fun x : ℝ => show
      Measure.map (fun y : ℝ => -x / 2 + a * y) volume =
        ENNReal.ofReal (2 / Real.sqrt 3) • volume from by
      rw [show (fun y : ℝ => -x / 2 + a * y) = ((-x / 2 + ·) ∘ (a * ·)) by rfl]
      rw [← Measure.map_map (by fun_prop : Measurable (-x / 2 + ·))
        (by fun_prop : Measurable (a * ·))]
      rw [Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
        Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
      simp [a, inv_div])
  have heq : horizontalPhase = fun x : Phase => (id x.1, -x.1 / 2 + a * x.2) := by
    funext x
    simp only [horizontalPhase, id_eq, a]
    congr 1
    ring
  change Measure.map horizontalPhase ((volume : Measure ℝ).prod volume) =
    ENNReal.ofReal (2 / Real.sqrt 3) • ((volume : Measure ℝ).prod volume)
  rw [heq, H.map_eq, Measure.prod_smul_right]

theorem physicalPeriodCell_volume :
    volume.real physicalPeriodCell = (2 / Real.sqrt 3) * (2 * Real.pi)^2 := by
  rw [measureReal_def, physicalPeriodCell,
    ← Measure.map_apply continuous_horizontalPhase.measurable phasePeriodSquare_measurable,
    horizontalPhase_map_volume, smul_apply, smul_eq_mul, phasePeriodSquare_volume,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.sqrt 3),
    ENNReal.toReal_ofReal (sq_nonneg (2 * Real.pi))]

theorem physicalPeriodCell_volume_pos : 0 < volume.real physicalPeriodCell := by
  rw [physicalPeriodCell_volume]
  positivity

/-- The constant horizontal Jacobian relating the two period cells. -/
theorem physicalPeriodIntegral_comp_horizontalPhase (F : Phase → ℝ) (hF : Continuous F) :
    (∫ x in physicalPeriodCell, F (horizontalPhase x)) =
      (2 / Real.sqrt 3) * ∫ p in phasePeriodSquare, F p := by
  rw [← integral_map_of_stronglyMeasurable
    continuous_horizontalPhase.measurable hF.stronglyMeasurable]
  rw [physicalPeriodCell, ← Measure.restrict_map
    continuous_horizontalPhase.measurable phasePeriodSquare_measurable,
    horizontalPhase_map_volume, Measure.restrict_smul, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.sqrt 3), smul_eq_mul]

theorem phasePeriodSquare_integral (F : Phase → ℝ) (hF : Continuous F) :
    (∫ p in phasePeriodSquare, F p) =
      ∫ b in (0 : ℝ)..(2 * Real.pi), ∫ a in (0 : ℝ)..(2 * Real.pi), F (a,b) := by
  have hi : IntegrableOn F phasePeriodSquare :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change Integrable F (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
    phasePeriodSquare) at hi
  change (∫ p in phasePeriodSquare, F p ∂(volume : Measure ℝ).prod volume) = _
  rw [phasePeriodSquare, ← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm F hi]
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Icc_eq_integral_Ioc]

/-- In normalized averages, the constant horizontal Jacobian cancels. -/
theorem physicalPeriodAverage_comp_horizontalPhase (F : Phase → ℝ) (hF : Continuous F) :
    physicalPeriodAverage (fun x => F (horizontalPhase x)) =
      (∫ b in (0 : ℝ)..(2 * Real.pi), ∫ a in (0 : ℝ)..(2 * Real.pi), F (a,b)) /
        (2 * Real.pi)^2 := by
  rw [physicalPeriodAverage, physicalPeriodIntegral_comp_horizontalPhase F hF,
    physicalPeriodCell_volume, phasePeriodSquare_integral F hF,
    mul_div_mul_left _ _ (by positivity : 0 < 2 / Real.sqrt 3).ne']

end ABG4.Periodic
