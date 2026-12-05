module

public import ABG4.RellichR42LiftCutoffs

@[expose] public section

namespace ABG4.Periodic

open ABG4.TaperedGenerator Filter Harmonic MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

/-- A fixed horizontal projection containing the radius-.469 localization. -/
def r42EnergyProjection : Set Phase :=
  Icc (-(469/1000 : ℝ)) (469/1000) ×ˢ Icc (-(469/1000 : ℝ)) (469/1000)

theorem isCompact_r42EnergyProjection : IsCompact r42EnergyProjection :=
  isCompact_Icc.prod isCompact_Icc

theorem volume_r42EnergyProjection_le : volume r42EnergyProjection ≤ 1 := by
  rw [r42EnergyProjection, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem hproj_r42EnergyProjection {y : Space} (hy : ‖y‖ ≤ (469/1000:ℝ)) :
    (cartCoordinates y).1 ∈ r42EnergyProjection := by
  have h (i : Fin 3) := (PiLp.norm_apply_le y i).trans hy
  exact ⟨abs_le.mp (h 0), abs_le.mp (h 1)⟩

theorem volume_r42_window_le_one {Q : Set Space} (hQ : Q ⊆ ball 0 (469/1000 : ℝ)) :
    volume Q ≤ 1 := by
  let S := r42EnergyProjection ×ˢ Icc (-(469/1000 : ℝ)) (469/1000)
  have hS : MeasurableSet S := isCompact_r42EnergyProjection.measurableSet.prod measurableSet_Icc
  have hSub : Q ⊆ cartCoordinates ⁻¹' S := by
    intro y hy
    have hh : ‖y‖ ≤ (469/1000:ℝ) :=
      (show ‖y‖ < (469/1000:ℝ) by simpa [mem_ball, dist_zero_right] using hQ hy).le
    exact ⟨hproj_r42EnergyProjection hh, abs_le.mp ((PiLp.norm_apply_le y 2).trans hh)⟩
  refine (measure_mono hSub).trans ?_
  rw [measurePreserving_cartCoordinates.measure_preimage hS.nullMeasurableSet]
  change volume (r42EnergyProjection ×ˢ _) ≤ _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  have h := volume_r42EnergyProjection_le
  rw [Measure.volume_eq_prod] at h
  calc
    _ ≤ 1*1 := mul_le_mul' h (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
    _ = _ := one_mul _

/-- Uniform volume of a vertical translated band over a projected set. -/
theorem volume_cartesian_band {S : Set Phase} (hS : MeasurableSet S)
    {P : Phase → ℝ} (hP : Continuous P) {a b : ℝ} :
    volume {y : Space | (cartCoordinates y).1 ∈ S ∧
      P (cartCoordinates y).1 + a ≤ y 2 ∧ y 2 ≤ P (cartCoordinates y).1 + b} =
      volume S * ENNReal.ofReal (b-a) := by
  let B : Set (Phase × ℝ) := {w | w.1 ∈ S ∧ P w.1+a ≤ w.2 ∧ w.2 ≤ P w.1+b}
  have hB : MeasurableSet B :=
    (hS.preimage measurable_fst).inter
      ((isClosed_le ((hP.comp continuous_fst).add continuous_const) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd ((hP.comp continuous_fst).add continuous_const)).measurableSet)
  change volume (cartCoordinates ⁻¹' B) = _
  rw [measurePreserving_cartCoordinates.measure_preimage hB.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hB]
  have hInner (p : Phase) :
      volume ((Prod.mk p) ⁻¹' B) = S.indicator (fun _ ↦ ENNReal.ofReal (b-a)) p := by
    by_cases hp : p ∈ S
    · have hE : (Prod.mk p) ⁻¹' B = Icc (P p+a) (P p+b) := by ext z; simp [B,hp]
      rw [hE, Real.volume_Icc, indicator_of_mem hp]
      congr 1
      ring
    · have hE : (Prod.mk p) ⁻¹' B = ∅ := by ext z; simp [B,hp]
      rw [hE, measure_empty, indicator_of_notMem hp]
  simp_rw [hInner]
  rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- The fluid-side support of the thin lift has volume at most eleven
mesh widths. -/
theorem r42_lift_film_volume {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    {Q : Set Space} (hQ : Q ⊆ ball 0 (469/1000 : ℝ))
    (hAbove : ∀ y ∈ Q, (profile d).height (r42Horizontal y) < y 2)
    (hLip : LipschitzWith 1 (taperRoot d)) :
    volume (Q ∩ {y | r42VerticalDistance d y ≤ 8*r42MeshWidth}) ≤
      ENNReal.ofReal (11*r42MeshWidth) := by
  let B : Set Space := {y | (cartCoordinates y).1 ∈ r42EnergyProjection ∧
    (taperRoot d ∘ rellichHorizontalPoint) (cartCoordinates y).1 + -(3*r42MeshWidth) ≤ y 2 ∧
    y 2 ≤ (taperRoot d ∘ rellichHorizontalPoint) (cartCoordinates y).1 + 8*r42MeshWidth}
  have hSub : Q ∩ {y | r42VerticalDistance d y ≤ 8*r42MeshWidth} ⊆ B := by
    intro y hy
    have hyN : ‖y‖ ≤ (469/1000:ℝ) :=
      (show ‖y‖ < (469/1000:ℝ) by simpa [mem_ball, dist_zero_right] using hQ hy.1).le
    have hD := (abs_le.mp (r42_height_lift_gap d hLip (r42Horizontal y))).1
    have hP := hAbove y hy.1
    refine ⟨hproj_r42EnergyProjection hyN, ?_, ?_⟩
    · change taperRoot d (r42Horizontal y) + -(3*r42MeshWidth) ≤ y 2
      linarith only [hD,hP]
    · change y 2 ≤ taperRoot d (r42Horizontal y) + 8*r42MeshWidth
      have h : y 2 - taperRoot d (r42Horizontal y) ≤ 8*r42MeshWidth := hy.2
      linarith only [h]
  refine (measure_mono hSub).trans ?_
  dsimp only [B]
  rw [volume_cartesian_band isCompact_r42EnergyProjection.measurableSet
    ((taperRoot_continuous d hT).comp rellichHorizontalPoint.continuous)]
  rw [show 8*r42MeshWidth - -(3*r42MeshWidth) = 11*r42MeshWidth by ring]
  exact mul_le_of_le_one_left' volume_r42EnergyProjection_le

#print axioms volume_cartesian_band
#print axioms r42_lift_film_volume

end

end ABG4.Periodic
