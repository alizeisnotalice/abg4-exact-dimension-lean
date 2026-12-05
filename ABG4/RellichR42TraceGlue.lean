module

public import ABG4.RellichR42TraceBudget

@[expose] public section

namespace ABG4.Periodic

open ABG4.PeriodicPropagation ABG4.TaperedGenerator
open Filter Function Harmonic MeasureTheory Set
open scoped Topology

noncomputable section

/-- The certified lower bound for the periodic vertical derivative transfers
to the actual smooth tapered zero. -/
theorem r42_taperRoot_vertical_one_eighth_from_boundary {T : Phase → ℝ}
    (hT : Continuous T) (hTper : PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) (x : Ambient 2) :
    let d := taper_data_of_boundary hT hTper hRange hRoot hVertical
    (1/8:ℝ) ≤ fieldVertical x (taperRoot d x) := by
  let d := taper_data_of_boundary hT hTper hRange hRoot hVertical
  let z := taperRoot d x
  have hz : T (scaledPhase x) ≤ z/epsilon+2 := by
    have hbase := (taperRoot_spec d x).1.1
    have hh := div_le_div_of_nonneg_right hbase epsilon_pos.le
    have he := lowerRoot_unscale T x
    linarith only [hh,he]
  have hv := vertical_one_eighth_above_graph hT hTper
    (fun p => (hRange p).1) hVertical (scaledPhase x) _ hz
  simpa only [min_eq_right (by norm_num : (1/8:ℝ) ≤ 1)] using fieldVertical_lower x z hv

/-- A globally smooth comparison extension preserves the trace derivative
at points whose graph germs lie in the open agreement set. -/
theorem rellichTraceGradSq_eq_of_eqOn_open {P : Phase → ℝ} (hP : Continuous P)
    {G V : Phase × ℝ → ℝ} {O : Set (Phase × ℝ)} (hO : IsOpen O) (hEq : EqOn G V O)
    {p : Phase} (hp : (p,P p) ∈ O) :
    rellichTraceGradSq P G p = rellichTraceGradSq P V p := by
  have hGraph : Continuous (fun q : Phase ↦ (q,P q)) := continuous_id.prodMk hP
  have hNear := (hGraph.tendsto p).eventually (hO.mem_nhds hp)
  have hSame : rellichGraphTrace P G =ᶠ[𝓝 p] rellichGraphTrace P V := by
    filter_upwards [hNear] with q hq
    exact hEq hq
  simp only [rellichTraceGradSq, rellichSlopeSq, hSame.fderiv_eq]

/-- Transfer an almost-everywhere Rellich trace estimate to a comparison
extension that agrees on an open neighborhood of the graph over the window. -/
theorem ae_rellichTraceGradSq_le_of_eqOn_open {P : Phase → ℝ} (hP : Continuous P)
    {G V : Phase × ℝ → ℝ} {O : Set (Phase × ℝ)} (hO : IsOpen O) (hEq : EqOn G V O)
    {S : Set Phase} (hS : MeasurableSet S) (hBottom : ∀ p ∈ S, (p,P p) ∈ O) {C : ℝ}
    (hB : ∀ᵐ p ∂volume.restrict S, rellichTraceGradSq P V p ≤ C) :
    ∀ᵐ p ∂volume.restrict S, rellichTraceGradSq P G p ≤ C := by
  filter_upwards [ae_restrict_mem (μ := volume) hS, hB] with p hp hb
  exact (rellichTraceGradSq_eq_of_eqOn_open hP hO hEq (hBottom p hp)).trans_le hb

#print axioms r42_taperRoot_vertical_one_eighth_from_boundary
#print axioms ae_rellichTraceGradSq_le_of_eqOn_open

end
end ABG4.Periodic
