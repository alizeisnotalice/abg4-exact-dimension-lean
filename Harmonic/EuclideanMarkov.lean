module

public import Harmonic.EuclideanWiener
public import Harmonic.Markov
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Abel

/-!
# The natural-filtration Markov property for Euclidean Brownian motion

Scalar past and future paths factor as a product. Regrouping a finite product
of these pairs gives independence of the vector past and the centered vector
future. The deterministic identity can then be stopped.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

public section

namespace Harmonic

noncomputable section

private def coordinatesPast {n : ℕ} (s : Time) (paths : ScalarPaths n) : ScalarPaths n :=
  fun i ↦ stoppedPast s (paths i)

private def coordinatesFuture {n : ℕ} (s : Time) (paths : ScalarPaths n) : ScalarPaths n :=
  fun i ↦ futurePath s (paths i)

private theorem measurable_scalarPast (s : Time) : Measurable (stoppedPast (E := ℝ) s) :=
  (measurable_stoppedPast s).mono
    ((pathEvaluationFiltration (E := ℝ)).le s) le_rfl

private theorem measurable_scalarFuture (s : Time) : Measurable (futurePath (E := ℝ) s) :=
  measurable_futurePath_stopped measurable_const

private theorem measurable_coordinatesPast {n : ℕ} (s : Time) :
    Measurable (coordinatesPast (n := n) s) :=
  .of_eval fun i ↦ (measurable_scalarPast s).comp (measurable_pi_apply i)

private theorem measurable_coordinatesFuture {n : ℕ} (s : Time) :
    Measurable (coordinatesFuture (n := n) s) :=
  .of_eval fun i ↦ (measurable_scalarFuture s).comp (measurable_pi_apply i)

private theorem map_coordinatesFuture (n : ℕ) (s : Time) :
    (coordinateWiener n).map (coordinatesFuture s) = coordinateWiener n := by
  unfold coordinatesFuture
  rw [coordinateWiener_eq_pi, Measure.pi_map_pi (fun _ ↦ (measurable_scalarFuture s).aemeasurable)]
  simp only [map_futurePath_wiener]

private theorem indepFun_coordinatesPast_future (n : ℕ) (s : Time) :
    IndepFun (coordinatesPast s) (coordinatesFuture s) (coordinateWiener n) := by
  let past := stoppedPast (E := ℝ) s
  let future := futurePath (E := ℝ) s
  let pair : ScalarPaths n → Fin n → Path ℝ × Path ℝ :=
    fun paths i ↦ (past (paths i), future (paths i))
  have hpast : Measurable past := measurable_scalarPast s
  have hfuture : Measurable future := measurable_scalarFuture s
  have hpair : Measurable pair :=
    .of_eval fun i ↦ (hpast.prodMk hfuture).comp (measurable_pi_apply i)
  have hmap : (coordinateWiener n).map pair =
      Measure.pi (fun _ : Fin n ↦ (wienerMeasure.map past).prod (wienerMeasure.map future)) := by
    rw [coordinateWiener_eq_pi]
    change (Measure.pi (fun _ : Fin n ↦ wienerMeasure)).map
      (fun x i ↦ (past (x i), future (x i))) = _
    rw [Measure.pi_map_pi (fun _ ↦ (hpast.prodMk hfuture).aemeasurable)]
    congr 1
    funext i
    exact (indepFun_stoppedPast_futurePath_wiener s).map_prod_eq_prod_map_map
      hpast.aemeasurable hfuture.aemeasurable
  let regroup := MeasurableEquiv.arrowProdEquivProdArrow (Path ℝ) (Path ℝ) (Fin n)
  have hRegroup := (measurePreserving_arrowProdEquivProdArrow
    (Path ℝ) (Path ℝ) (Fin n)
    (fun _ ↦ wienerMeasure.map past) (fun _ ↦ wienerMeasure.map future)).map_eq
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_coordinatesPast s).aemeasurable (measurable_coordinatesFuture s).aemeasurable).2
  change (coordinateWiener n).map (regroup ∘ pair) =
    ((coordinateWiener n).map (coordinatesPast s)).prod
      ((coordinateWiener n).map (coordinatesFuture s))
  rw [← Measure.map_map regroup.measurable hpair, hmap]
  refine hRegroup.trans ?_
  unfold coordinatesPast coordinatesFuture
  rw [coordinateWiener_eq_pi,
    Measure.pi_map_pi (fun _ ↦ hpast.aemeasurable),
    Measure.pi_map_pi (fun _ ↦ hfuture.aemeasurable)]

private theorem stoppedPast_assemblePaths {n : ℕ} (pole : Ambient n) (s : Time)
    (paths : ScalarPaths n) :
    stoppedPast s (assemblePaths pole paths) = assemblePaths pole (coordinatesPast s paths) := by
  ext t
  simp only [stoppedPast_apply, assemblePaths_apply, coordinatesPast]

private theorem futurePath_assemblePaths {n : ℕ} (pole : Ambient n) (s : Time)
    (paths : ScalarPaths n) :
    futurePath s (assemblePaths pole paths) = assemblePaths 0 (coordinatesFuture s paths) := by
  ext t i
  simp only [futurePath_apply, PiLp.sub_apply, assemblePaths_coordinate, coordinatesFuture]
  change (pole.ofLp i + paths i (s + t)) - (pole.ofLp i + paths i s) =
    0 + (paths i (s + t) - paths i s)
  abel

theorem map_futurePath_euclideanWiener {n : ℕ} (pole : Ambient n) (s : Time) :
    (euclideanWiener n pole).map (futurePath s) = euclideanWiener n 0 := by
  have hF : Measurable (futurePath (E := Ambient n) s) :=
    measurable_futurePath_stopped measurable_const
  rw [euclideanWiener_eq_map, Measure.map_map hF (measurable_assemblePaths pole)]
  rw [show futurePath s ∘ assemblePaths pole =
    assemblePaths 0 ∘ coordinatesFuture s from funext (futurePath_assemblePaths pole s)]
  rw [← Measure.map_map (measurable_assemblePaths 0) (measurable_coordinatesFuture s),
    map_coordinatesFuture, ← euclideanWiener_eq_map]

theorem indepFun_stoppedPast_futurePath_euclideanWiener {n : ℕ} (pole : Ambient n) (s : Time) :
    IndepFun (stoppedPast s) (futurePath s) (euclideanWiener n pole) := by
  have hpast : Measurable (stoppedPast (E := Ambient n) s) :=
    (measurable_stoppedPast s).mono ((pathEvaluationFiltration (E := Ambient n)).le s) le_rfl
  have hfuture : Measurable (futurePath (E := Ambient n) s) :=
    measurable_futurePath_stopped measurable_const
  have h := (indepFun_coordinatesPast_future n s).comp (measurable_assemblePaths pole)
    (measurable_assemblePaths 0)
  rw [show assemblePaths pole ∘ coordinatesPast s =
      stoppedPast s ∘ assemblePaths pole from (funext (stoppedPast_assemblePaths pole s)).symm,
    show assemblePaths 0 ∘ coordinatesFuture s =
      futurePath s ∘ assemblePaths pole from (funext (futurePath_assemblePaths pole s)).symm] at h
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro A B hA hB
  rw [euclideanWiener_eq_map, Measure.map_apply (measurable_assemblePaths pole)
    ((hpast hA).inter (hfuture hB)),
    Measure.map_apply (measurable_assemblePaths pole) (hpast hA),
    Measure.map_apply (measurable_assemblePaths pole) (hfuture hB), preimage_inter]
  exact h A B hA hB

theorem map_restrict_futurePath_euclideanWiener {n : ℕ} (pole : Ambient n) (s : Time)
    {A : Set (Path (Ambient n))}
    (hA : MeasurableSet[(pathEvaluationFiltration (E := Ambient n)) s] A) :
    ((euclideanWiener n pole).restrict A).map (futurePath s) =
      euclideanWiener n pole A • euclideanWiener n 0 := by
  have hm : Measurable (futurePath (E := Ambient n) s) :=
    measurable_futurePath_stopped measurable_const
  have hI := (IndepFun_iff_Indep _ _ _).1
    (indepFun_stoppedPast_futurePath_euclideanWiener pole s)
  rw [← pathEvaluationFiltration_eq_stoppedPast_comap] at hI
  ext U hU
  rw [Measure.map_apply hm hU, Measure.restrict_apply (hm hU), smul_apply, smul_eq_mul,
    inter_comm, (Indep_iff _ _ _).mp hI _ _ hA ⟨U, hU, rfl⟩,
    ← Measure.map_apply hm hU, map_futurePath_euclideanWiener]

/-- Strong Markov law for finite stopping times of the natural Euclidean path filtration. -/
theorem map_restrict_futurePath_finiteStoppingTime_euclideanWiener {n : ℕ} (pole : Ambient n)
    {τ : Path (Ambient n) → Time}
    (hτ : IsStoppingTime (pathEvaluationFiltration (E := Ambient n))
      (fun path ↦ (τ path : WithTop Time)))
    {A : Set (Path (Ambient n))} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ((euclideanWiener n pole).restrict A).map (fun path ↦ futurePath (τ path) path) =
      euclideanWiener n pole A • euclideanWiener n 0 :=
  map_restrict_futurePath_finiteStoppingTime
    (fun s _ hs ↦ map_restrict_futurePath_euclideanWiener pole s hs) hτ hA

/-- The first exit from an open domain is a stopping time of the raw path filtration. -/
theorem exitTime_isStoppingTime {n : ℕ} {domain : Set (Ambient n)} (hOpen : IsOpen domain) :
    IsStoppingTime (pathEvaluationFiltration (E := Ambient n)) (exitTime domain) := by
  intro t
  change MeasurableSet[(pathEvaluationFiltration (E := Ambient n)) t]
    {path : Path (Ambient n) | exitTime domain path ≤ (t : ℝ≥0∞)}
  have hEq : {path : Path (Ambient n) | exitTime domain path ≤ (t : ℝ≥0∞)} =
      (stoppedPast t) ⁻¹' {path : Path (Ambient n) | exitTime domain path ≤ (t : ℝ≥0∞)} := by
    ext path
    change exitTime domain path ≤ (t : ℝ≥0∞) ↔
      exitTime domain (stoppedPast t path) ≤ (t : ℝ≥0∞)
    rw [exitTime_le_iff_exists hOpen, exitTime_le_iff_exists hOpen]
    constructor <;> rintro ⟨u, hu, hExit⟩ <;>
      exact ⟨u, hu, by simpa only [stoppedPast_apply, min_eq_left hu] using hExit⟩
  rw [hEq]
  exact (measurable_stoppedPast t) ((isClosed_exitTime_le hOpen t).measurableSet)

/-- At the first exit from a bounded open set, the centered future is
independent of every stopped-history event. -/
theorem map_restrict_futurePath_exitTime_euclideanWiener {n : ℕ} (hn : 0 < n)
    (pole : Ambient n) {domain : Set (Ambient n)} (hOpen : IsOpen domain)
    (hbounded : Bornology.IsBounded domain) {A : Set (Path (Ambient n))}
    (hA : MeasurableSet[(exitTime_isStoppingTime hOpen).measurableSpace] A) :
    ((euclideanWiener n pole).restrict A).map
      (fun path ↦ futurePath (exitTime domain path).toNNReal path) =
      euclideanWiener n pole A • euclideanWiener n 0 := by
  exact map_restrict_futurePath_aeFiniteStoppingTime
    (fun s _ hs ↦ map_restrict_futurePath_euclideanWiener pole s hs)
    (exitTime_isStoppingTime hOpen) hA
    (ae_restrict_of_ae (euclideanWiener_ae_finiteExit hn pole hbounded))

end

end Harmonic
