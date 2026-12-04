module

public import ABG4.SixFaces
public import Harmonic.PolarPoint
public import Harmonic.CoordinateSymmetry
public import Harmonic.HalfSpaceExit

@[expose] public section
namespace ABG4.SixFaces
open Set MeasureTheory Filter Harmonic
open scoped ENNReal

noncomputable def transverseOffset (sign : Fin 2 → Bool) : Ambient 2 :=
  WithLp.toLp 2 fun i => if sign i then 1/2 else -(1/2:ℝ)

noncomputable def rotateAxis (i : Fin 3) := signedPoint (Equiv.swap i 2) (fun _ => false)

noncomputable def edgeLine (i : Fin 3) (sign : Fin 2 → Bool) : Set (Ambient 3) :=
  (dropLast ∘ rotateAxis i) ⁻¹' {transverseOffset sign}

/-- The union of the twelve complete axis lines through the edges of the
unit cube centered at the origin. -/
noncomputable def edgeLines : Set (Ambient 3) := ⋃ i, ⋃ sign, edgeLine i sign

theorem measurable_edgeLines : MeasurableSet edgeLines := by
  apply MeasurableSet.iUnion; intro i
  apply MeasurableSet.iUnion; intro sign
  exact ((continuous_dropLast 2).comp (continuous_signedPoint _ _)).measurable (measurableSet_singleton _)

/-- Two distinct coordinates of absolute value one half specify one of the
twelve axis lines, regardless of the remaining coordinate. -/
theorem mem_edgeLines_of_two_abs {x : Ambient 3} {i j : Fin 3} (hij : i ≠ j)
    (hi : |x.ofLp i| = 1/2) (hj : |x.ofLp j| = 1/2) : x ∈ edgeLines := by
  have distinct (k l : Fin 3) : k ≠ l ↔ k.val ≠ l.val := Fin.ext_iff.not
  have unused : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> (first | contradiction | decide)
  obtain ⟨k, hki, hkj⟩ := unused
  let y := (dropLast ∘ rotateAxis k) x
  have hy (t : Fin 2) : |y.ofLp t| = 1/2 := by
    let u := Equiv.swap k 2 t.castSucc
    have huk : u ≠ k := by
      intro h
      have eq : Equiv.swap k 2 t.castSucc = Equiv.swap k 2 2 := by
        rw [Equiv.swap_apply_right]
        exact h
      have ht := (Equiv.swap k 2).injective eq
      have hval := congrArg Fin.val ht
      change t.val = 2 at hval
      omega
    have hu : u = i ∨ u = j := by
      by_contra! h
      rw [distinct] at hij hki hkj huk
      simp only [distinct] at h
      omega
    change |x.ofLp u| = 1/2
    rcases hu with eq | eq
    · simpa [eq] using hi
    · simpa [eq] using hj
  let s : Fin 2 → Bool := fun t => decide (0 ≤ y.ofLp t)
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨s, ?_⟩⟩
  change y = transverseOffset s
  apply WithLp.ofLp_injective
  funext t
  change y.ofLp t = if s t then 1/2 else -(1/2:ℝ)
  by_cases ht : 0 ≤ y.ofLp t
  · simpa only [s, decide_eq_true_eq, ht, ite_true, abs_of_nonneg ht] using hy t
  · have ht' : y.ofLp t < 0 := lt_of_not_ge ht
    simp only [s, decide_eq_true_eq, ht, ite_false]
    linarith only [hy t, abs_of_neg ht']

theorem center_avoids_edges :
    ∀ᵐ w ∂euclideanWiener 3 0, ∀ t, w t ∉ edgeLines := by
  have oneLine (i : Fin 3) (s : Fin 2 → Bool) :
      ∀ᵐ w ∂euclideanWiener 3 0, ∀ t, w t ∉ edgeLine i s := by
    let perm := Equiv.swap i 2
    let flip := fun _ : Fin 3 => false
    let F := signedPath perm flip
    have hm : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun t =>
      (continuous_signedPoint perm flip).measurable.comp (ContinuousMap.measurable_eval t)
    have hmap : MeasurePreserving F (euclideanWiener 3 0) (euclideanWiener 3 (signedPoint perm flip 0)) :=
      ⟨hm, map_signedPath_euclideanWiener perm flip 0⟩
    have hne : dropLast (signedPoint perm flip 0) ≠ transverseOffset s := by
      intro eq
      have zeroCoord := congrArg (fun x : Ambient 2 => x.ofLp 0) eq
      change (if false then -(0:ℝ) else 0) = (if s 0 then 1/2 else -(1/2:ℝ)) at zeroCoord
      split at zeroCoord <;> split at zeroCoord <;> norm_num at *
    exact hmap.quasiMeasurePreserving.ae (euclideanWiener_ae_avoids_lastAxisLine hne)
  have all := ae_all_iff.mpr (fun i => ae_all_iff.mpr (oneLine i))
  filter_upwards [all] with w hw t ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  obtain ⟨s, hs⟩ := mem_iUnion.mp hi
  exact hw i s t hs

theorem harmonicMeasure_edges_zero {D : Set (Ambient 3)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    harmonicMeasure D 0 edgeLines = 0 := by
  have hf := euclideanWiener_ae_finiteExit (n := 3) (by decide) 0 hb
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hf,
    Measure.map_apply (measurable_exitPoint hD) measurable_edgeLines]
  have h : ∀ᵐ w ∂euclideanWiener 3 0, exitPoint D w ∉ edgeLines :=
    center_avoids_edges.mono fun _ hw => hw _
  change (euclideanWiener 3 0) {w | exitPoint D w ∈ edgeLines} = 0
  simpa only [not_not] using ae_iff.mp h

noncomputable def facePermutation (f : Face) := Equiv.swap (2 : Fin 3) f.1
def faceFlip (f : Face) (i : Fin 3) : Bool := if i=2 then f.2 else false
noncomputable def facetShift : Ambient 3 := WithLp.toLp 2 fun i => if i=2 then 1/2 else 0

/-- The last coordinate is positive in the face's inward half-space. -/
noncomputable def faceChart (f : Face) :=
  affineCoordinateMap (facePermutation f) (faceFlip f) facetShift

theorem faceChart_vertical (f : Face) (x : Ambient 3) :
    (faceChart f x).ofLp 2 = 1/2-faceHeight f x := by
  change (if (2:Fin 3)=2 then (1/2:ℝ) else 0) +
    (if faceFlip f 2 then -x.ofLp (facePermutation f 2) else x.ofLp (facePermutation f 2)) = _
  simp only [ite_true, faceFlip, facePermutation, Equiv.swap_apply_left]
  cases h : f.2 <;> simp [faceHeight,h]
  ring

theorem isolated_in_lower_slab {f : Face} {G : Set (Ambient 3)} (contained : G ⊆ pyramid f)
    {x : Ambient 3} (hx : x ∈ inward f ∪ G) : -(1/10) ≤ (faceChart f x).ofLp 2 := by
  rw [faceChart_vertical]
  rcases hx with h|h
  · change faceHeight f x < 1/2 at h
    linarith
  · obtain ⟨k, hk⟩ := exists_ne f.1
    have hh := (abs_lt.mp (contained h k hk)).2
    linarith only [hh, abs_nonneg (x.ofLp k)]

theorem face_isolated_ae_finite (f : Face) (G : Set (Ambient 3)) (contained : G ⊆ pyramid f)
    (pole : Ambient 3) :
    ∀ᵐ w ∂euclideanWiener 3 pole, exitTime (inward f ∪ G) w ≠ ⊤ := by
  let F := affineCoordinatePath (facePermutation f) (faceFlip f) facetShift
  have action (w : Path (Ambient 3)) (t : Time) : (F w) t = faceChart f (w t) :=
    affineCoordinatePath_apply _ _ _ _ _
  have hm : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun t => by
    simp only [action]
    exact (continuous_affineCoordinateMap _ _ _).measurable.comp (ContinuousMap.measurable_eval t)
  have mp : MeasurePreserving F (euclideanWiener 3 pole) (euclideanWiener 3 (faceChart f pole)) :=
    ⟨hm, map_affineCoordinatePath_euclideanWiener _ _ _ _⟩
  have low := mp.quasiMeasurePreserving.ae
    (euclideanWiener_ae_hits_lower_coordinate (faceChart f pole) 2 (-(1/10)))
  filter_upwards [low] with w hw
  obtain ⟨t, ht⟩ := hw
  rw [action] at ht
  exact (exitTime_ne_top_iff _ _).2 ⟨t, fun h => (not_lt_of_ge (isolated_in_lower_slab contained h)) ht⟩

end ABG4.SixFaces
