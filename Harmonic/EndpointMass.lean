module

public import Harmonic.EuclideanWiener
public import Harmonic.Exhaustion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace Harmonic
open Filter Metric MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

theorem wiener_eval_open_pos {n : ℕ} (p : Ambient n) {t : Time} (ht : t ≠ 0)
    {U : Set (Ambient n)} (hU : IsOpen U) (hN : U.Nonempty) :
    0 < euclideanWiener n p {w | w t ∈ U} := by
  let eval := fun w : Path ℝ => w t
  let read := fun a : ScalarPaths n => fun i => a i t
  let shift := fun v : Fin n → ℝ => p + WithLp.toLp 2 v
  have hread : Measurable read := .of_eval fun i =>
    (ContinuousMap.measurable_eval (Y := ℝ) t).comp (measurable_pi_apply i)
  have hshift : Continuous shift := continuous_const.add (PiLp.continuous_toLp 2 _)
  have hmu : (coordinateWiener n).map read = Measure.pi (fun _ : Fin n => gaussianReal 0 t) := by
    rw [coordinateWiener_eq_pi]
    have hh := Measure.pi_map_pi (μ := fun _ : Fin n => wienerMeasure)
      (f := fun _ : Fin n => eval) (fun _ => (ContinuousMap.measurable_eval t).aemeasurable)
    have heval := (isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq
    simpa [read, eval, heval] using hh
  have hpre : shift ⁻¹' U |>.Nonempty := by
    obtain ⟨z,hz⟩ := hN
    refine ⟨(z-p).ofLp, ?_⟩
    simpa [shift] using hz
  have : Measure.IsOpenPosMeasure (gaussianReal 0 t) :=
    ⟨fun s hs hne hs0 => hs.measure_ne_zero (volume : Measure ℝ) hne
      (gaussianReal_absolutelyContinuous' 0 ht hs0)⟩
  have hp := (hU.preimage hshift).measure_pos (Measure.pi (fun _ : Fin n => gaussianReal 0 t)) hpre
  change 0 < euclideanWiener n p ((fun w : Path (Ambient n) => w t) ⁻¹' U)
  rw [euclideanWiener_eq_map, Measure.map_apply (measurable_assemblePaths p)
    (hU.measurableSet.preimage (ContinuousMap.measurable_eval t))]
  rw [← hmu, Measure.map_apply hread (hU.preimage hshift).measurableSet] at hp
  exact hp

/-- Uniform mass for a positive-radius terminal target whose center varies in
a compact set. The proof takes a finite cover of centers by half-radius balls. -/
theorem compact_endpoint_mass {n : ℕ} (p : Ambient n) {t : Time} (ht : t ≠ 0)
    (K : Set (Ambient n)) (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ENNReal, 0 < δ ∧ ∀ z ∈ K, δ ≤ euclideanWiener n p {w | w t ∈ ball z c} := by
  classical
  obtain ⟨T,hcov⟩ := hK.elim_finite_subcover (fun z : Ambient n => ball z (c/2))
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, mem_ball_self (by positivity)⟩)
  let q := fun z : Ambient n => euclideanWiener n p {w | w t ∈ ball z (c/2)}
  have hq (z : Ambient n) : 0 < q z := wiener_eval_open_pos p ht isOpen_ball
    ⟨z, mem_ball_self (by positivity)⟩
  by_cases hT : T.Nonempty
  · refine ⟨T.inf' hT q, (Finset.lt_inf'_iff hT).mpr (fun i _ => hq i), ?_⟩
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hcov hz)
    refine (Finset.inf'_le q hi).trans (measure_mono ?_)
    intro w hw
    change dist (w t) i < c/2 at hw
    change dist z i < c/2 at hzi
    change dist (w t) z < c
    linarith [dist_triangle (w t) i z, dist_comm i z]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcov hz)
    exact (hT ⟨i,hi⟩).elim

end Harmonic
