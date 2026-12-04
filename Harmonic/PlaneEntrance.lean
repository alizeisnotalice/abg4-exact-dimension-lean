module

public import Harmonic.IndependentCoordinate
public import Harmonic.HalfSpaceExit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace Harmonic
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The upper coordinate half-space in ambient dimension `n + 1`. -/
def upperHalfSpace (n : ℕ) : Set (Ambient (n + 1)) := {x | 0 < x.ofLp (Fin.last n)}

theorem isOpen_upperHalfSpace (n : ℕ) : IsOpen (upperHalfSpace n) :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n))

theorem upperHalfSpace_ae_finiteExit {n : ℕ} (p : Ambient (n + 1)) :
    ∀ᵐ w ∂euclideanWiener (n + 1) p, exitTime (upperHalfSpace n) w ≠ ⊤ :=
  euclideanWiener_ae_finiteExit_of_lower_coordinate_bound p (Fin.last n)
    (fun _ hx => le_of_lt (show 0 < _ from hx))

/-- Brownian first exit from the upper half-space, projected to the horizontal plane. -/
noncomputable def halfSpaceEntrance {n : ℕ} (p : Ambient (n + 1)) : Measure (Ambient n) :=
  (harmonicMeasure (upperHalfSpace n) p).map dropLast

instance {n : ℕ} (p : Ambient (n + 1)) : IsProbabilityMeasure (halfSpaceEntrance p) := by
  have : IsProbabilityMeasure (harmonicMeasure (upperHalfSpace n) p) :=
    firstExitLaw_isProbabilityMeasure (isOpen_upperHalfSpace n) _ (upperHalfSpace_ae_finiteExit p)
  exact (Measure.isProbabilityMeasure_map_iff (continuous_dropLast n).measurable.aemeasurable).2
    inferInstance

private theorem finitePower_absolutelyContinuous {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) : (Measure.pi (fun _ : Fin n => μ)) ≪ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).symm e
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)).symm e
    have hp := (h.prod ih).map e.symm.measurable
    rw [hm.map_eq, hn.map_eq] at hp
    exact hp

/-- At a positive deterministic time, Euclidean Brownian motion has precisely the
    Lebesgue null sets. -/
theorem wiener_eval_absolutelyContinuous {n : ℕ} (p : Ambient n) {t : Time} (ht : t ≠ 0) :
    ((euclideanWiener n p).map (fun w : Path (Ambient n) => w t) ≪ volume) ∧
      (volume ≪ (euclideanWiener n p).map (fun w : Path (Ambient n) => w t)) := by
  let read : ScalarPaths n → (Fin n → ℝ) := fun a i => a i t
  let shift : (Fin n → ℝ) → Ambient n := fun v => p + WithLp.toLp 2 v
  have hread : Measurable read := .of_eval fun i =>
    (ContinuousMap.measurable_eval (Y := ℝ) t).comp (measurable_pi_apply i)
  have hshift : MeasurePreserving shift volume volume :=
    (measurePreserving_add_left (volume : Measure (Ambient n)) p).comp (PiLp.volume_preserving_toLp (Fin n))
  have hmu : (coordinateWiener n).map read = Measure.pi (fun _ : Fin n => gaussianReal 0 t) := by
    rw [coordinateWiener_eq_pi]
    have hh := Measure.pi_map_pi (μ := fun _ : Fin n => wienerMeasure)
      (f := fun _ : Fin n => fun (w : Path ℝ) => w t)
      (fun _ => (ContinuousMap.measurable_eval t).aemeasurable)
    simpa [read, (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq] using hh
  have heq : ((euclideanWiener n p).map (fun w : Path (Ambient n) => w t)) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 t)).map shift := by
    rw [euclideanWiener_eq_map, Measure.map_map (ContinuousMap.measurable_eval t)
      (measurable_assemblePaths p)]
    change (coordinateWiener n).map (shift ∘ read) = _
    rw [← Measure.map_map hshift.measurable hread, hmu]
  rw [heq, ← hshift.map_eq]
  exact ⟨(finitePower_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 ht) n).map hshift.measurable,
    (finitePower_absolutelyContinuous (gaussianReal_absolutelyContinuous' 0 ht) n).map hshift.measurable⟩

/-- Mixing the time of a Brownian observation by any independent, almost surely positive
    time keeps exactly the Lebesgue null sets. -/
theorem independent_positive_eval_null_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (p : Ambient n)
    (τ : Ω → Time) (hτ : Measurable τ) (hpos : ∀ᵐ z ∂μ, τ z ≠ 0)
    {S : Set (Ambient n)} (hS : MeasurableSet S) :
    ((μ.prod (euclideanWiener n p)).map (fun z : Ω × Path (Ambient n) => z.2 (τ z.1))) S = 0
      ↔ volume S = 0 := by
  let obs : Ω × Path (Ambient n) → Ambient n := fun z => z.2 (τ z.1)
  have hobs : Measurable obs := continuous_eval.measurable.comp
    (measurable_snd.prodMk (hτ.comp measurable_fst))
  rw [Measure.map_apply hobs hS, Measure.measure_prod_null (hobs hS)]
  have hsec : ∀ᵐ z ∂μ, euclideanWiener n p (Prod.mk z ⁻¹' obs ⁻¹' S) = 0 ↔ volume S = 0 := by
    filter_upwards [hpos] with z hz
    change euclideanWiener n p ((fun w : Path (Ambient n) => w (τ z)) ⁻¹' S) = 0 ↔ volume S = 0
    rw [← Measure.map_apply (ContinuousMap.measurable_eval _) hS]
    exact ⟨fun h => (wiener_eval_absolutelyContinuous p hz).2 h,
      fun h => (wiener_eval_absolutelyContinuous p hz).1 h⟩
  exact (Filter.eventually_congr hsec).trans Filter.eventually_const

private theorem exitTime_upperHalfSpace_eq {n : ℕ} (p : Ambient (n + 1))
    (w : Path (Ambient (n + 1))) :
    exitTime (upperHalfSpace n) w =
      exitTime (Ioi (-(p.ofLp (Fin.last n)))) (lastNoise p w) := by
  have h : outsideTimes (upperHalfSpace n) w =
      outsideTimes (Ioi (-(p.ofLp (Fin.last n)))) (lastNoise p w) := by
    ext t
    change (¬ 0 < (w t).ofLp (Fin.last n)) ↔
      ¬ -(p.ofLp (Fin.last n)) < (w t).ofLp (Fin.last n) - p.ofLp (Fin.last n)
    exact not_congr (by constructor <;> intro hlt <;> linarith)
  unfold exitTime
  rw [h]

private theorem scalar_downward_time_pos (c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂wienerMeasure, (exitTime (Ioi (-c)) z).toNNReal ≠ 0 := by
  have hzero : ∀ᵐ z ∂wienerMeasure, z 0 = 0 := by
    have h := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval 0
    rw [gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  filter_upwards [hzero, wiener_ae_hits_lower_level (-c)] with z hz hhit
  have hfin : exitTime (Ioi (-c)) z ≠ ⊤ := (exitTime_ne_top_iff _ _).2 (by
    obtain ⟨t, ht⟩ := hhit
    exact ⟨t, not_lt_of_ge ht⟩)
  intro ht
  have hco := ENNReal.coe_toNNReal hfin
  have hle : exitTime (Ioi (-c)) z ≤ ((0 : Time) : ℝ≥0∞) := by
    rw [← hco, ht]
  obtain ⟨t, ht, hout⟩ := (exitTime_le_iff_exists isOpen_Ioi z 0).mp hle
  have htz : t = 0 := nonpos_iff_eq_zero.mp ht
  exact hout (by simp [htz, hz, hc])

/-- The law of the projected first hit is a mixture of horizontal Gaussian laws
    at the independent vertical first-hit time. -/
theorem halfSpaceEntrance_eq_independent_eval {n : ℕ} (p : Ambient (n + 1)) :
    halfSpaceEntrance p =
      (wienerMeasure.prod (euclideanWiener n (dropLast p))).map
        (fun z : Path ℝ × Path (Ambient n) =>
          z.2 (exitTime (Ioi (-(p.ofLp (Fin.last n)))) z.1).toNNReal) := by
  let τ : Path ℝ → Time := fun z => (exitTime (Ioi (-(p.ofLp (Fin.last n)))) z).toNNReal
  let obs : Path ℝ × Path (Ambient n) → Ambient n := fun z => z.2 (τ z.1)
  let split := fun w : Path (Ambient (n + 1)) => (dropPath w, lastNoise p w)
  have hτ : Measurable τ := ENNReal.measurable_toNNReal.comp (measurable_exitTime isOpen_Ioi)
  have hobs : Measurable obs := continuous_eval.measurable.comp
    (measurable_snd.prodMk (hτ.comp measurable_fst))
  have hspl : Measurable split := (measurable_dropPath n).prodMk (measurable_lastNoise p)
  have hcomp : dropLast ∘ exitPoint (upperHalfSpace n) = obs ∘ Prod.swap ∘ split := by
    funext w
    change dropLast (w (exitTime (upperHalfSpace n) w).toNNReal) =
      dropLast (w (exitTime (Ioi (-(p.ofLp (Fin.last n)))) (lastNoise p w)).toNNReal)
    rw [exitTime_upperHalfSpace_eq p]
  rw [halfSpaceEntrance, harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit
    _ _ (upperHalfSpace_ae_finiteExit p), Measure.map_map (continuous_dropLast n).measurable
    (measurable_exitPoint (isOpen_upperHalfSpace n)), hcomp,
    ← Measure.map_map hobs (measurable_swap.comp hspl),
    ← Measure.map_map measurable_swap hspl]
  change (((euclideanWiener (n + 1) p).map split).map Prod.swap).map obs = _
  rw [wiener_last_independent, Measure.prod_swap]

/-- The horizontal position where Brownian motion from a positive-height pole first
    reaches the plane has precisely the Euclidean Lebesgue null sets. -/
theorem halfSpaceEntrance_absolutelyContinuous {n : ℕ} (p : Ambient (n + 1))
    (hp : p ∈ upperHalfSpace n) : halfSpaceEntrance p ≪ volume ∧ volume ≪ halfSpaceEntrance p := by
  have hpos : 0 < p.ofLp (Fin.last n) := hp
  have hτ := ENNReal.measurable_toNNReal.comp
    (measurable_exitTime (domain := Ioi (-(p.ofLp (Fin.last n)))) isOpen_Ioi)
  have h (S : Set (Ambient n)) (hS : MeasurableSet S) : halfSpaceEntrance p S = 0 ↔ volume S = 0 := by
    rw [halfSpaceEntrance_eq_independent_eval p]
    exact independent_positive_eval_null_iff wienerMeasure (dropLast p) _ hτ
      (scalar_downward_time_pos _ hpos) hS
  exact ⟨Measure.AbsolutelyContinuous.mk (fun S hS => (h S hS).2),
    Measure.AbsolutelyContinuous.mk (fun S hS => (h S hS).1)⟩

theorem halfSpaceEntrance_null_iff {n : ℕ} (p : Ambient (n + 1))
    (hp : p ∈ upperHalfSpace n) {S : Set (Ambient n)} :
    halfSpaceEntrance p S = 0 ↔ volume S = 0 :=
  ⟨fun h => (halfSpaceEntrance_absolutelyContinuous p hp).2 h,
    fun h => (halfSpaceEntrance_absolutelyContinuous p hp).1 h⟩

/-- The ambient first-hit distribution is concentrated on the plane, for a pole
    in the upper half-space. -/
theorem upperHalfSpace_harmonic_ae_last_zero {n : ℕ} {p : Ambient (n + 1)}
    (hp : p ∈ upperHalfSpace n) :
    ∀ᵐ x ∂harmonicMeasure (upperHalfSpace n) p, x.ofLp (Fin.last n) = 0 := by
  have hfront : frontier (upperHalfSpace n) ⊆ {x | x.ofLp (Fin.last n) = 0} := by
    intro x hx
    rw [frontier, (isOpen_upperHalfSpace n).interior_eq] at hx
    have hle : x.ofLp (Fin.last n) ≤ 0 := not_lt.mp hx.2
    have hsub : upperHalfSpace n ⊆ {y : Ambient (n + 1) | 0 ≤ y.ofLp (Fin.last n)} := by
      intro y hy
      exact (show 0 < y.ofLp (Fin.last n) from hy).le
    have hnonneg : 0 ≤ x.ofLp (Fin.last n) := closure_minimal hsub
      (isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n))) hx.1
    exact le_antisymm hle hnonneg
  exact (ae_iff.mpr (harmonicMeasure_frontier_compl (isOpen_upperHalfSpace n) hp)).mono hfront

end Harmonic
