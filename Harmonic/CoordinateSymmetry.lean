module

public import Harmonic.NestedExit
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Signed coordinate changes of the first-exit law

Every choice of a coordinate face of a box can be brought to the
horizontal plane using a permutation, reflections, and translation.
-/

open MeasureTheory ProbabilityTheory Set

public section

namespace Harmonic

noncomputable section

private theorem map_negPath_wiener : wienerMeasure.map (fun w : Path ℝ ↦ -w) = wienerMeasure := by
  have hMeas : Measurable (fun w : Path ℝ ↦ -w) := by fun_prop
  refine scalar_path_measure_eq_of_isPreBrownian ⟨fun times ↦ ?_⟩
    isBrownianReal_wiener.toIsPreBrownianReal
  have hRead : Measurable (fun w : Path ℝ ↦ times.restrict fun t ↦ w t) :=
    .of_eval fun t ↦ ContinuousMap.measurable_eval (t : Time)
  refine ⟨hRead.aemeasurable, ?_⟩
  rw [Measure.map_map hRead hMeas]
  exact (isBrownianReal_wiener.toIsPreBrownianReal.neg.hasLaw times).map_eq

@[expose] def signedPoint {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (x : Ambient n) : Ambient n :=
  WithLp.toLp 2 fun i ↦ if flip i then -x.ofLp (perm i) else x.ofLp (perm i)

theorem continuous_signedPoint {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Continuous (signedPoint perm flip) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : flip i
  · simp only [ite_eq_left h]
    exact continuous_neg.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (perm i))
  · simpa only [ite_eq_right h] using (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (perm i))

@[expose] def signedPath {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (w : Path (Ambient n)) : Path (Ambient n) :=
  ⟨fun t ↦ signedPoint perm flip (w t), (continuous_signedPoint perm flip).comp w.continuous⟩

private theorem measurable_signedPath {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    Measurable (signedPath perm flip) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (continuous_signedPoint perm flip).measurable.comp (ContinuousMap.measurable_eval t)

theorem map_signedPath_euclideanWiener {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (p : Ambient n) :
    (euclideanWiener n p).map (signedPath perm flip) = euclideanWiener n (signedPoint perm flip p) := by
  let reorder : ScalarPaths n ≃ᵐ ScalarPaths n :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Path ℝ) perm.symm
  let changeSign (i : Fin n) (w : Path ℝ) : Path ℝ := if flip i then -w else w
  let applySigns : ScalarPaths n → ScalarPaths n := fun w i ↦ changeSign i (w i)
  have hChange (i : Fin n) : Measurable (changeSign i) := by
    by_cases h : flip i
    · simpa only [changeSign, ite_eq_left h] using
        (show Measurable (fun w : Path ℝ ↦ -w) by fun_prop)
    · simpa only [changeSign, ite_eq_right h] using
        (show Measurable (fun w : Path ℝ ↦ w) by fun_prop)
  have hSigns : Measurable applySigns := .of_eval fun i ↦ (hChange i).comp (measurable_pi_apply i)
  have hPerm : (coordinateWiener n).map reorder = coordinateWiener n :=
    (measurePreserving_piCongrLeft (α := fun _ : Fin n ↦ Path ℝ)
      (fun _ : Fin n ↦ wienerMeasure) perm.symm).map_eq
  have hFlip : (coordinateWiener n).map applySigns = coordinateWiener n := by
    rw [coordinateWiener_eq_pi, Measure.pi_map_pi (fun i ↦ (hChange i).aemeasurable)]
    congr 1
    funext i
    by_cases h : flip i
    · simpa only [changeSign, ite_eq_left h] using map_negPath_wiener
    · simp only [changeSign, ite_eq_right h, Measure.map_id']
  have hRead (w : ScalarPaths n) (i : Fin n) : reorder w i = w (perm i) := by
    simp [reorder, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hAssembly : signedPath perm flip ∘ assemblePaths p =
      assemblePaths (signedPoint perm flip p) ∘ applySigns ∘ reorder := by
    funext w
    ext t i
    simp only [Function.comp_apply, signedPath, ContinuousMap.coe_mk, signedPoint,
      WithLp.ofLp_toLp, assemblePaths_coordinate, applySigns, hRead]
    by_cases h : flip i <;> simp [changeSign, h, add_comm]
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_signedPath perm flip)
    (measurable_assemblePaths p), hAssembly, ← Function.comp_assoc,
    ← Measure.map_map ((measurable_assemblePaths _).comp hSigns) reorder.measurable,
    hPerm, ← Measure.map_map (measurable_assemblePaths _) hSigns, hFlip, ← euclideanWiener_eq_map]

theorem map_translatePath_euclideanWiener_add {n : ℕ} (a p : Ambient n) :
    (euclideanWiener n p).map (translatePath a) = euclideanWiener n (a + p) := by
  have hm : Measurable (translatePath a) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  simp only [euclideanWiener_eq_map]
  rw [Measure.map_map hm (measurable_assemblePaths p)]
  congr 1
  funext w
  ext t i
  simp only [Function.comp_apply, translatePath_apply, assemblePaths_apply, add_assoc]

/-- Reflection, permutation, then translation in the original coordinates. -/
@[expose] def affineCoordinateMap {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (a : Ambient n) (x : Ambient n) : Ambient n := a + signedPoint perm flip x

theorem continuous_affineCoordinateMap {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (a : Ambient n) : Continuous (affineCoordinateMap perm flip a) :=
  continuous_const.add (continuous_signedPoint perm flip)

@[expose] def affineCoordinatePath {n : ℕ} (perm : Equiv.Perm (Fin n)) (flip : Fin n → Bool)
    (a : Ambient n) : Path (Ambient n) → Path (Ambient n) :=
  translatePath a ∘ signedPath perm flip

@[simp] theorem affineCoordinatePath_apply {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (a : Ambient n) (w : Path (Ambient n)) (t : Time) :
    affineCoordinatePath perm flip a w t = affineCoordinateMap perm flip a (w t) := by
  simp only [affineCoordinatePath, Function.comp_apply, translatePath_apply,
    affineCoordinateMap, signedPath, ContinuousMap.coe_mk]

private theorem measurable_affineCoordinatePath {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (a : Ambient n) : Measurable (affineCoordinatePath perm flip a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simp only [affineCoordinatePath_apply]
    exact (continuous_affineCoordinateMap perm flip a).measurable.comp (ContinuousMap.measurable_eval t)

theorem map_affineCoordinatePath_euclideanWiener {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (a p : Ambient n) :
    (euclideanWiener n p).map (affineCoordinatePath perm flip a) =
      euclideanWiener n (affineCoordinateMap perm flip a p) := by
  have hTranslate : Measurable (translatePath a) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [affineCoordinatePath, ← Measure.map_map hTranslate (measurable_signedPath perm flip),
    map_signedPath_euclideanWiener, map_translatePath_euclideanWiener_add]
  rfl

/-- Ordinary harmonic measure transforms under the affine coordinate
symmetries even if some paths have infinite lifetime. -/
theorem harmonicMeasure_affineCoordinate_apply {n : ℕ} (perm : Equiv.Perm (Fin n))
    (flip : Fin n → Bool) (a p : Ambient n) {D S : Set (Ambient n)}
    (hD : IsOpen D) (hS : MeasurableSet S) :
    harmonicMeasure (affineCoordinateMap perm flip a ⁻¹' D) p
        (affineCoordinateMap perm flip a ⁻¹' S) =
      harmonicMeasure D (affineCoordinateMap perm flip a p) S := by
  let f := affineCoordinateMap perm flip a
  let F := affineCoordinatePath perm flip a
  have hf : Continuous f := continuous_affineCoordinateMap perm flip a
  have hF : Measurable F := measurable_affineCoordinatePath perm flip a
  have hOpen : IsOpen (f ⁻¹' D) := hD.preimage hf
  have hClock (w : Path (Ambient n)) : exitTime D (F w) = exitTime (f ⁻¹' D) w := by
    have hOut : outsideTimes D (F w) = outsideTimes (f ⁻¹' D) w := by
      ext t
      simp only [F, f, outsideTimes, mem_ofPred_eq, affineCoordinatePath_apply, mem_preimage]
    unfold exitTime
    rw [hOut]
  have hPoint (w : Path (Ambient n)) : exitPoint D (F w) = f (exitPoint (f ⁻¹' D) w) := by
    unfold exitPoint
    rw [hClock]
    exact affineCoordinatePath_apply perm flip a w _
  change harmonicMeasure (f ⁻¹' D) p (f ⁻¹' S) = harmonicMeasure D (f p) S
  simp only [harmonicMeasure_eq_firstExitLaw, firstExitLaw]
  rw [Measure.map_apply (measurable_exitPoint hOpen) (hS.preimage hf.measurable),
    Measure.map_apply (measurable_exitPoint hD) hS,
    Measure.restrict_apply ((hS.preimage hf.measurable).preimage (measurable_exitPoint hOpen)),
    Measure.restrict_apply (hS.preimage (measurable_exitPoint hD))]
  rw [← map_affineCoordinatePath_euclideanWiener perm flip a p,
    Measure.map_apply hF ((hS.preimage (measurable_exitPoint hD)).inter (measurableSet_finiteExit hD))]
  congr 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hPoint, hClock]

end

end Harmonic
