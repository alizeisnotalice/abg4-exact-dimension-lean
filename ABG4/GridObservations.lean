module

public import ABG4.GridEntropy
public import Mathlib.MeasureTheory.Measure.Real
public import Harmonic.PathExit

@[expose] public section
namespace ABG4
open MeasureTheory Set Finset

private theorem fiber_sum {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (f : Ω → I)
    (hf : ∀ i, MeasurableSet (f ⁻¹' {i})) :
    (∑ i, μ.real (A ∩ f ⁻¹' {i})) = μ.real A := by
  simp_rw [inter_comm A, ← measureReal_restrict_apply' hA]
  rw [sum_measureReal_preimage_singleton univ (fun i _ => hf i)]
  simp

/-- Both marginals and the excursion mass here are computed from the same
observations under the same probability law. -/
theorem observed_grid_transport {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → I) (Y : Ω → J)
    (hX : ∀ i, MeasurableSet (X ⁻¹' {i})) (hY : ∀ j, MeasurableSet (Y ⁻¹' {j}))
    (nearby : J → Finset I) (L : ℕ) (hL : 0 < L) (lists : ∀ j, (nearby j).card ≤ L) :
    gridEntropy (fun i => μ.real (X ⁻¹' {i})) - gridEntropy (fun j => μ.real (Y ⁻¹' {j}))
    ≤ Real.log (2*L) + μ.real {w | X w ∉ nearby (Y w)}*Real.log (2*Fintype.card I) := by
  classical
  let p (i : I) (j : J) := μ.real ((X ⁻¹' {i}) ∩ (Y ⁻¹' {j}))
  have R (i : I) : ∑ j, p i j = μ.real (X ⁻¹' {i}) := fiber_sum μ _ (hX i) _ hY
  have C (j : J) : ∑ i, p i j = μ.real (Y ⁻¹' {j}) := by
    simpa [p, inter_comm] using fiber_sum μ _ (hY j) _ hX
  have m : (∑ i, ∑ j, p i j) = 1 := by
    simp_rw [R]
    rw [sum_measureReal_preimage_singleton (μ := μ) univ (fun i _ => hX i)]
    simp
  let bad := {w | X w ∉ nearby (Y w)}
  have repr : bad = ⋃ (i : I) (j : J), if i ∈ nearby j then ∅ else X ⁻¹' {i} ∩ Y ⁻¹' {j} := by
    ext w
    simp only [bad, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      exact ⟨X w, Y w, by simp [h]⟩
    · rintro ⟨i,j,h⟩
      split_ifs at h with hh
      · exact h.elim
      · obtain ⟨rfl,rfl⟩ := h
        exact hh
  have hbad : MeasurableSet bad := by
    rw [repr]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => by
      split_ifs
      · exact MeasurableSet.empty
      · exact (hX i).inter (hY j)
  have B : (∑ i, ∑ j, if i ∈ nearby j then 0 else p i j) = μ.real bad := by
    calc
      _ = ∑ i, ∑ j, μ.real ((bad ∩ X ⁻¹' {i}) ∩ Y ⁻¹' {j}) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : i ∈ nearby j
        · have empty : (bad ∩ X ⁻¹' {i}) ∩ Y ⁻¹' {j} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.2
            rintro w ⟨⟨hw,hx⟩,hy⟩
            exact hw (by simpa [show X w=i from hx, show Y w=j from hy] using h)
          simp [empty,h]
        · have E : (bad ∩ X ⁻¹' {i}) ∩ Y ⁻¹' {j} = X ⁻¹' {i} ∩ Y ⁻¹' {j} := by
            ext w
            constructor
            · exact fun hw => ⟨hw.1.2,hw.2⟩
            · rintro ⟨hx,hy⟩
              exact ⟨⟨by simpa [bad,show X w=i from hx,show Y w=j from hy] using h,hx⟩,hy⟩
          simp [E,h,p]
      _ = ∑ i, μ.real (bad ∩ X ⁻¹' {i}) := sum_congr rfl fun i _ =>
        fiber_sum μ _ (hbad.inter (hX _)) _ hY
      _ = _ := fiber_sum μ _ hbad _ hX
  have H := grid_transport_bound p (fun _ _ => ENNReal.toReal_nonneg) m nearby L hL lists
  simpa only [R,C,B] using H

end ABG4
