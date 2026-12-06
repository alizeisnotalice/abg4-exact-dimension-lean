module

public import Harmonic.EuclideanWiener
public import Harmonic.Exhaustion
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Set
open scoped ENNReal

def dropLast {n : ℕ} (x : Ambient (n+1)) : Ambient n :=
  WithLp.toLp 2 (fun i : Fin n => x.ofLp i.castSucc)

theorem continuous_dropLast (n : ℕ) : Continuous (@dropLast n) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) i.castSucc)

def dropPath {n : ℕ} (w : Path (Ambient (n+1))) : Path (Ambient n) :=
  ContinuousMap.comp ⟨dropLast, continuous_dropLast n⟩ w

theorem measurable_dropPath (n : ℕ) : Measurable (@dropPath n) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (continuous_dropLast n).measurable.comp (ContinuousMap.measurable_eval t)

theorem exitTime_cylinder {n : ℕ} (D : Set (Ambient n)) (w : Path (Ambient (n+1))) :
    exitTime (dropLast ⁻¹' D) w = exitTime D (dropPath w) := rfl

theorem exitPoint_cylinder {n : ℕ} (D : Set (Ambient n)) (w : Path (Ambient (n+1))) :
    dropLast (exitPoint (dropLast ⁻¹' D) w) = exitPoint D (dropPath w) := rfl

/-- Projection of the *finite-exit* law from an infinite transverse cylinder.
This commutation holds even for path measures with positive non-exit mass. -/
theorem exitLaw_cylinder {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (law : Measure (Path (Ambient (n+1)))) :
    (firstExitLaw (dropLast ⁻¹' D) law).map dropLast =
      firstExitLaw D (law.map dropPath) := by
  have ho := hD.preimage (continuous_dropLast n)
  rw [firstExitLaw, firstExitLaw, Measure.map_map (continuous_dropLast n).measurable
    (measurable_exitPoint ho), Measure.restrict_map (measurable_dropPath n)
    (measurableSet_finiteExit hD), Measure.map_map (measurable_exitPoint hD) (measurable_dropPath n)]
  rfl

theorem scalar_marginal {n : ℕ} :
    (Measure.pi (fun _ : Fin (n+1) => wienerMeasure)).map
      (fun x i => x (Fin.castSucc (n := n) i)) =
      Measure.pi (fun _ : Fin n => wienerMeasure) := by
  let M := Measure.pi (fun _ : Fin n => wienerMeasure)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => wienerMeasure) (Fin.last n))
  have hp : MeasurePreserving Prod.snd (wienerMeasure.prod M) M := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_snd_prod]
    simp
  have hcomp := (hp.comp h).map_eq
  convert hcomp using 2
  funext p i
  change p i.castSucc = p ((Fin.last n).succAbove i)
  rw [Fin.succAbove_last_apply]

/-- Coordinate projection of the path-space Wiener probability, with arbitrary pole. -/
theorem wiener_projection {n : ℕ} (p : Ambient (n+1)) :
    (euclideanWiener (n+1) p).map dropPath = euclideanWiener n (dropLast p) := by
  let forget : ScalarPaths (n+1) → ScalarPaths n :=
    fun a i => a i.castSucc
  have hm : Measurable forget := .of_eval fun i => measurable_pi_apply i.castSucc
  have h := scalar_marginal (n := n)
  have hc : (coordinateWiener (n+1)).map forget = coordinateWiener n := by
    simpa [coordinateWiener_eq_pi, forget] using h
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_dropPath n) (measurable_assemblePaths p)]
  have hcomm : dropPath ∘ assemblePaths p = assemblePaths (dropLast p) ∘ forget := by
    funext a
    ext t i
    rfl
  rw [hcomm, ← Measure.map_map (measurable_assemblePaths _) hm, hc, euclideanWiener_eq_map]

/-- The projected ordinary exit law for the infinite transverse product is
exactly the old harmonic measure. No boundary regularity is required. -/
theorem harmonic_product_projection {n : ℕ} (p : Ambient (n+1)) {D : Set (Ambient n)}
    (hD : IsOpen D) :
    (harmonicMeasure (dropLast ⁻¹' D) p).map dropLast = harmonicMeasure D (dropLast p) := by
  rw [harmonicMeasure_eq_firstExitLaw, exitLaw_cylinder hD, wiener_projection,
    harmonicMeasure_eq_firstExitLaw]

end ABG5
