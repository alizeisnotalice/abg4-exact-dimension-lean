module

public import ABG4.PhysicalPreGroupReflectedFlux
public import ABG4.PhysicalMixedFiniteAge
public import ABG4.PhysicalEdgeStrip

@[expose] public section
namespace ABG4.PhysicalActualFiniteAge
open Set Metric Filter MeasureTheory Harmonic Finset PhysicalStage WidthAgeGeometry PhysicalMixedLayout
  PhysicalMixedPreGroup PhysicalMixedLongWidth PhysicalMixedFiniteAge RoundedGenerator SixFaces PhysicalGroupFlatBall
  PhysicalGroupFluxLaw PhysicalPreGroupReflectedFlux PhysicalFiniteGroupCharge WidthAgeFlux
  PhysicalEdgeStrip
open scoped ENNReal

noncomputable section

/-- The two formulations of the closed projected core agree. -/
theorem square_d_eq_projectedCore : square (Certificate.d : ℝ) = projectedCore := by
  ext x
  simp only [square,projectedCore,mem_ofPred_eq,Fin.forall_fin_two,abs_le,Set.mem_Icc]

set_option maxHeartbeats 900000 in
/-- The measured finite-age charge at a fixed width. Each coarse term is
paid by the literal pre-group core mass. The deep input is the bound on
actual post-site events in terms of the literal serial old core mass. -/
theorem actual_mixed_finite_age_sum_of_deep_analytic_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ)
    (hFine : ∀ n ∈ widthSites (layout (roundedNodeHeight tapered) p) k,
      (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
        ENNReal.ofReal (Certificate.actualAge : ℝ)*
          oldPlaneLaw (fluidStage p (positiveProfile B) (tree tapered p).site n)
            ((tree tapered p).site n).placement projectedCore) :
    let W := widthSites (layout (roundedNodeHeight tapered) p) k
    (∑ j ∈ Finset.range 8192, horizontalRootMeasure (mixedGraft B p) (actualMixedWidthLag B p k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*
        (∑ n ∈ W, oldPlaneLaw (preGroupFluid B p k) ((tree tapered p).site n).placement projectedCore) +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*
        (∑ n ∈ W, oldPlaneLaw (fluidStage p (positiveProfile B) (tree tapered p).site n)
          ((tree tapered p).site n).placement projectedCore) +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k := by
  dsimp only
  classical
  let L := layout (roundedNodeHeight tapered) p
  let W := widthSites L k
  let Q (n : ℕ) := ((tree tapered p).site n).placement
  let μ (n : ℕ) := oldPlaneLaw (preGroupFluid B p k) (Q n)
  let C := square (Certificate.d : ℝ)
  let m (n : ℕ) := (μ n).real C
  let a (n : ℕ) := oldPlaneLaw (fluidStage p (positiveProfile B) (tree tapered p).site n)
    (Q n) projectedCore
  have hLocal (n : W) : ∃ (ν : Measure (Ambient 3)) (s : ℝ), IsProbabilityMeasure ν ∧ 0 < s ∧
      (∀ᵐ z ∂ν, ‖z‖ ≤ 1) ∧ (μ n).restrict groupPadding ≤ paddedGroupFlux ν s ∧
      μ n C = paddedGroupFlux ν s C ∧ (Certificate.coreLower (12/5) : ℝ)*s ≤ m n :=
    actual_preGroup_reflected_oldPlaneLaw B p n.property
  choose ν' s' hν' hs' hv' hDom' hEq' hLower' using hLocal
  let ν (n : ℕ) := if hn : n ∈ W then ν' ⟨n,hn⟩ else Measure.dirac (0 : Ambient 3)
  let s (n : ℕ) := if hn : n ∈ W then s' ⟨n,hn⟩ else 0
  let _ (n : ℕ) : IsProbabilityMeasure (ν n) := by
    unfold ν
    split_ifs with hn
    · exact hν' ⟨n,hn⟩
    · infer_instance
  have hs (n : ℕ) : 0 ≤ s n := by
    unfold s
    split_ifs with hn
    · exact (hs' ⟨n,hn⟩).le
    · exact le_rfl
  have hv (n : ℕ) : ∀ᵐ z ∂ν n, ‖z‖ ≤ 1 := by
    unfold ν
    split_ifs with hn
    · exact hv' ⟨n,hn⟩
    · exact ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet |>.mpr (by simp)
  have hDom (n : ℕ) (hn : n ∈ W) : (μ n).restrict groupPadding ≤ paddedGroupFlux (ν n) (s n) := by
    simpa only [ν,s,dite_eq_left hn] using hDom' ⟨n,hn⟩
  have hLower (n : ℕ) (hn : n ∈ W) : (Certificate.coreLower (12/5) : ℝ)*s n ≤ m n := by
    simpa only [s,dite_eq_left hn] using hLower' ⟨n,hn⟩
  have hm (n : ℕ) : 0 ≤ m n := ENNReal.toReal_nonneg
  have hCore (n : ℕ) : ENNReal.ofReal (m n) = μ n C := by
    apply ENNReal.ofReal_toReal
    change oldPlaneLaw (preGroupFluid B p k) (Q n) (square (Certificate.d : ℝ)) ≠ ⊤
    rw [oldPlaneLaw_apply (preGroup_isOpen B p k) (Q n) (measurableSet_square _)]
    exact measure_ne_top _ _
  have H := actual_mixed_finite_age_sum B p k ν hv s m hs hm a
    (fun n hn => actual_preGroup_comparison_ball B p hn) hDom
    (fun n _ => (hCore n).ge) hLower hFine
  change _ ≤ ENNReal.ofReal (Certificate.groupAge : ℝ)*(∑ n ∈ W, μ n projectedCore) +
    ENNReal.ofReal (Certificate.actualAge : ℝ)*(∑ n ∈ W, a n) + _
  simpa only [hCore,C,square_d_eq_projectedCore] using H

end

end ABG4.PhysicalActualFiniteAge
