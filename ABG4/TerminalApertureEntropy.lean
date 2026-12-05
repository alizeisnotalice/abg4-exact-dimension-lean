module

public import ABG4.TerminalGridEntropy
public import ABG4.TerminalOctadicCoarsening
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace ABG4

open Finset MeasureTheory Set
open scoped ENNReal symmDiff

/-- Splitting off an outside label leaves the normalized inside entropy
weighted by the inside mass, with a single binary entropy term. -/
theorem gridEntropy_eq_binary_add_normalized {I : Type*} [Fintype I]
    (r : I → ℝ) {M : ℝ} (hM : 0 < M) (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i = M) :
    gridEntropy (Sum.elim (fun _ : Unit => 1-M) r) =
      Real.binEntropy M + M*gridEntropy (fun i => r i/M) := by
  have split (i : I) : r i*Real.log (r i) =
      r i*Real.log M + M*((r i/M)*Real.log (r i/M)) := by
    rcases eq_or_lt_of_le (hr i) with hz | hp
    · rw [← hz]
      simp
    · rw [Real.log_div hp.ne' hM.ne']
      field_simp [hM.ne']
      ring
  unfold gridEntropy
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  simp_rw [split]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hsum]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  ring


section PhysicalMarginal

open Harmonic TerminalOctadicGrid

/-- The label of an actual aperture has the entropy of its normalized
restriction plus the binary entropy of entering it. -/
theorem gridEntropy_apertureLabel (μ : Measure Point) [IsProbabilityMeasure μ]
    (A : Set Point) (hA : MeasurableSet A) (hMass : 0 < μ.real A) (m : ℕ) :
    gridEntropy (fun j => μ.real (apertureLabel A m ⁻¹' {j})) =
      Real.binEntropy (μ.real A) + μ.real A*
        gridEntropy (fun i => ((μ A)⁻¹ • μ.restrict A).real (label m ⁻¹' {i})) := by
  classical
  let r (i : Alphabet m) := μ.real (A ∩ label m ⁻¹' {i})
  let M := μ.real A
  have hSum : ∑ i, r i = M := by
    have hUnion : (⋃ i ∈ (Finset.univ : Finset (Alphabet m)), A ∩ label m ⁻¹' {i}) = A := by
      ext x
      simp
    have hDisj : (↑(Finset.univ : Finset (Alphabet m)) : Set (Alphabet m)).PairwiseDisjoint
        (fun i => A ∩ label m ⁻¹' {i}) := by
      intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hx hy => hij ?_
      exact hx.2.symm.trans hy.2
    simpa only [r, M, hUnion] using (measureReal_biUnion_finset (μ := μ) hDisj
      (fun i _ => hA.inter (measurableSet_label_fiber m i))).symm
  have hLabel : (fun j => μ.real (apertureLabel A m ⁻¹' {j})) =
      Sum.elim (fun _ : Unit => 1-M) r := by
    funext j
    cases j with
    | inl u =>
      cases u
      have hOut : apertureLabel A m ⁻¹' {Sum.inl ()} = Aᶜ := by
        ext x
        exact apertureLabel_eq_outside_iff A m x
      rw [hOut, measureReal_compl hA]
      simp [M]
    | inr i =>
      have hIn : apertureLabel A m ⁻¹' {Sum.inr i} = A ∩ label m ⁻¹' {i} := by
        ext x
        exact apertureLabel_eq_inside_iff A m x i
      rw [hIn]
      rfl
  have hNorm : (fun i => r i/M) = fun i => ((μ A)⁻¹ • μ.restrict A).real (label m ⁻¹' {i}) := by
    funext i
    dsimp only [r, M]
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      measureReal_restrict_apply (measurableSet_label_fiber m i), inter_comm (label m ⁻¹' {i}),
      div_eq_mul_inv, mul_comm]
    simp only [measureReal_def]
  rw [hLabel, gridEntropy_eq_binary_add_normalized r hMass (fun _ => measureReal_nonneg) hSum, hNorm]

end PhysicalMarginal


section Observations

open Harmonic TerminalOctadicGrid

local instance (m : ℕ) : MeasurableSingletonClass (ApertureAlphabet m) where
  measurableSet_singleton j := by
    rw [measurableSet_sum_iff]
    exact ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

/-- Coarsening keeps the outside label and loses at most the logarithm of
twice the maximum number of fine subcubes. -/
theorem coarsen_apertureEntropy_le (μ : Measure Point) [IsProbabilityMeasure μ]
    {A : Set Point} (hA : MeasurableSet A) (inside : A ⊆ cube) {n m : ℕ} (hnm : n ≤ m) :
    gridEntropy (fun i => μ.real (apertureLabel A m ⁻¹' {i})) -
      gridEntropy (fun j => μ.real (apertureLabel A n ⁻¹' {j})) ≤
      Real.log 2 + 3*((m-n : ℕ) : ℝ)*Real.log 8 := by
  classical
  let near (a : ApertureAlphabet n) := Finset.univ.filter (fun b => coarsenAperture hnm b = a)
  have h := observed_grid_transport μ (apertureLabel A m) (apertureLabel A n)
    (fun i => measurable_apertureLabel hA m (measurableSet_singleton i))
    (fun j => measurable_apertureLabel hA n (measurableSet_singleton j))
    near (8^(3*(m-n))) (by positivity) (card_coarsenAperture_preimage_le hnm)
  have hBad : {x | apertureLabel A m x ∉ near (apertureLabel A n x)} = ∅ := by
    ext x
    simp [near, coarsen_apertureLabel hnm inside x]
  rw [hBad, measureReal_empty, zero_mul, add_zero, Nat.cast_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_mul] at h
  exact h

private def nearbyAperture (m k : ℕ) : ApertureAlphabet m → Finset (ApertureAlphabet m)
  | .inl _ => {Sum.inl ()}
  | .inr a => (nearby m k a).map ⟨Sum.inr, Sum.inr_injective⟩

private theorem nearbyAperture_card_le (m k : ℕ) (a : ApertureAlphabet m) :
    (nearbyAperture m k a).card ≤ (2*k+1)^3 := by
  cases a with
  | inl _ => simpa only [nearbyAperture, Finset.card_singleton] using
      Nat.succ_le_of_lt (show 0 < (2*k+1)^3 by positivity)
  | inr a =>
    simpa only [nearbyAperture, Finset.card_map] using card_nearby_le m k a

/-- The actual tagged octadic labels on two coupled observations have
neighboring cells unless the distance or aperture status test fails. -/
theorem apertureEntropy_transport {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → Point) (hX : Measurable X) (hY : Measurable Y)
    {A B : Set Point} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAcube : A ⊆ cube) (hBcube : B ⊆ cube) (m k : ℕ) :
    gridEntropy (fun i => μ.real ((apertureLabel A m ∘ X) ⁻¹' {i})) -
      gridEntropy (fun j => μ.real ((apertureLabel B m ∘ Y) ⁻¹' {j})) ≤
      Real.log (2*((2*k+1)^3 : ℕ)) +
        μ.real ({w | (k : ℝ)*radius m < dist (X w) (Y w)} ∪ ((X ⁻¹' A) ∆ (Y ⁻¹' B)))*
          Real.log (2*Fintype.card (ApertureAlphabet m)) := by
  classical
  let near := nearbyAperture m k
  let XX := apertureLabel A m ∘ X
  let YY := apertureLabel B m ∘ Y
  have h := observed_grid_transport μ XX YY
    (fun i => hX (measurable_apertureLabel hA m (measurableSet_singleton i)))
    (fun j => hY (measurable_apertureLabel hB m (measurableSet_singleton j)))
    near ((2*k+1)^3) (by positivity) (nearbyAperture_card_le m k)
  have hBad : {w | XX w ∉ near (YY w)} ⊆
      ({w | (k : ℝ)*radius m < dist (X w) (Y w)} ∪ ((X ⁻¹' A) ∆ (Y ⁻¹' B))) := by
    intro w hNot
    by_contra hFailure
    have hdist : dist (X w) (Y w) ≤ (k : ℝ)*radius m :=
      le_of_not_gt (fun hgt => hFailure (Or.inl hgt))
    have hAgree : X w ∈ A ↔ Y w ∈ B := by
      constructor
      · intro hx
        by_contra hy
        exact hFailure (Or.inr (mem_symmDiff.mpr (Or.inl ⟨hx, hy⟩)))
      · intro hy
        by_contra hx
        exact hFailure (Or.inr (mem_symmDiff.mpr (Or.inr ⟨hy, hx⟩)))
    apply hNot
    by_cases hx : X w ∈ A
    · have hy := hAgree.mp hx
      have hNear := label_mem_nearby (hAcube hx) (hBcube hy) hdist
      simpa [XX, YY, near, apertureLabel, hx, hy, nearbyAperture] using hNear
    · have hy : Y w ∉ B := fun hy => hx (hAgree.mpr hy)
      simp [XX, YY, near, apertureLabel, hx, hy, nearbyAperture]
  have hLog : 0 ≤ Real.log (2*Fintype.card (ApertureAlphabet m)) := by
    apply Real.log_nonneg
    have hcard : (1 : ℝ) ≤ Fintype.card (ApertureAlphabet m) := by
      exact_mod_cast (Fintype.card_pos (α := ApertureAlphabet m))
    linarith
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ := μ) hBad (measure_ne_top μ _)) hLog))

end Observations

end ABG4
