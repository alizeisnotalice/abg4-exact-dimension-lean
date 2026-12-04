module

public import Harmonic.NestedExit
public import Harmonic.PlaneEntrance

/-!
# Lebesgue entrance through the horizontal plane

For an outward domain above a finite lower coordinate bound, the actual
finite-pole exit law from any positive-height pole has the same null sets
as continuation from Lebesgue measure on the plane.
-/

open Filter MeasureTheory Set
open scoped ENNReal

public section

namespace Harmonic

noncomputable section

/-- Insertion of zero as the last coordinate. -/
@[expose] def planeEmbed {n : ℕ} (x : Ambient n) : Ambient (n + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 0)

theorem continuous_planeEmbed (n : ℕ) : Continuous (@planeEmbed n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using (continuous_const : Continuous fun _ : Ambient n ↦ (0 : ℝ))
  · simpa only [Fin.snoc_castSucc] using (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)

theorem planeEmbed_dropLast_of_last_zero {n : ℕ} {x : Ambient (n + 1)}
    (h : x.ofLp (Fin.last n) = 0) : planeEmbed (dropLast x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (dropLast x).ofLp 0 i = x.ofLp i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using h.symm
  · rw [Fin.snoc_castSucc]
    rfl

/-- The ambient half-space exit is the lift of its horizontal projection. -/
theorem map_planeEmbed_halfSpaceEntrance {n : ℕ} (p : Ambient (n + 1))
    (hp : p ∈ upperHalfSpace n) :
    (halfSpaceEntrance p).map planeEmbed = harmonicMeasure (upperHalfSpace n) p := by
  rw [halfSpaceEntrance, Measure.map_map (continuous_planeEmbed n).measurable
    (continuous_dropLast n).measurable]
  have hId : planeEmbed ∘ dropLast =ᵐ[harmonicMeasure (upperHalfSpace n) p] id :=
    (upperHalfSpace_harmonic_ae_last_zero hp).mono fun _ hx ↦
      planeEmbed_dropLast_of_last_zero hx
  rw [Measure.map_congr hId, Measure.map_id]

/-- The null class of the continued exit is independent of any positive-height
pole. It is determined by the continuation of Lebesgue entrance on the plane. -/
theorem harmonicMeasure_null_iff_planar_entrance {n : ℕ} {U : Set (Ambient (n + 1))}
    (hU : IsOpen U) (hSub : upperHalfSpace n ⊆ U) {a : ℝ}
    (hLower : ∀ x ∈ U, a ≤ x.ofLp (Fin.last n))
    (p : Ambient (n + 1)) (hp : p ∈ upperHalfSpace n) {S : Set (Ambient (n + 1))}
    (hS : MeasurableSet S) :
    harmonicMeasure U p S = 0 ↔
      (∫⁻ x : Ambient n, harmonicMeasure U (planeEmbed x) S) = 0 := by
  have hm := (continuous_planeEmbed n).measurable
  obtain ⟨hAC, hCA⟩ := halfSpaceEntrance_absolutelyContinuous p hp
  have hLeft := hAC.map hm
  have hRight := hCA.map hm
  rw [map_planeEmbed_halfSpaceEntrance p hp] at hLeft hRight
  rw [harmonicMeasure_nested_null_iff p (isOpen_upperHalfSpace n) hU hSub
      (fun x ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound x (Fin.last n) hLower)
      (volume.map planeEmbed) hLeft hRight hS]
  have hMass : Measurable (fun x : Ambient n ↦ harmonicMeasure U (planeEmbed x) S) :=
    (measurable_harmonicMeasure_apply hU hS).comp hm
  rw [lintegral_eq_zero_iff hMass]
  exact ae_map_iff hm.aemeasurable ((measurable_harmonicMeasure_apply hU hS)
    (measurableSet_singleton 0))

end

end Harmonic
