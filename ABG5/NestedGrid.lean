module

public import ABG5.ExitGrid
public import Harmonic.CorkscrewEscape
public import Harmonic.HalfSpaceExit
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Set Metric
open scoped ENNReal

/-- All finite poles have almost surely finite exits from this open-set model. -/
def FiniteExits {n : ℕ} (D : Set (Ambient n)) : Prop :=
  ∀ p, ∀ᵐ w ∂euclideanWiener n p, exitTime D w ≠ ⊤

theorem finiteExits_of_bounded {n : ℕ} (hn : 0 < n) {D : Set (Ambient n)}
    (hb : Bornology.IsBounded D) : FiniteExits D :=
  fun p => euclideanWiener_ae_finiteExit hn p hb

theorem finiteExits_of_lower_coordinate {n : ℕ} {D : Set (Ambient n)} (i : Fin n) {a : ℝ}
    (h : ∀ x ∈ D, a ≤ x i) : FiniteExits D :=
  fun p => euclideanWiener_ae_finiteExit_of_lower_coordinate_bound p i h

theorem FiniteExits.mono {n : ℕ} {D U : Set (Ambient n)} (h : FiniteExits U) (hs : D ⊆ U) :
    FiniteExits D := fun p => (h p).mono fun w hw => ne_top_of_le_ne_top hw (exitTime_mono_domain hs w)

/-- Quantitative concentration transfer for genuine nested Brownian exits.
The exceptional set E can include the parent edges or discarded collars.
The continuation error can be imposed almost everywhere under the smaller
domain's actual exit law. -/
theorem nested_grid_transfer_of_ae_finite {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hf : FiniteExits U) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (E : Set (Ambient n)) (hE : MeasurableSet E) {m δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hOld : ∀ T : Finset (Grid n), T.card ≤ k * 3^n →
      harmonicMeasure D p (cellEvent s T) ≤ m)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (S : Finset (Grid n)) (hS : S.card ≤ k) :
    harmonicMeasure U p (cellEvent s S) ≤ m+δ+ε := by
  classical
  let T := S.biUnion adjacent
  have hT : T.card ≤ k*3^n := (Finset.card_biUnion_le_card_mul S adjacent _
    (fun z _ => (adjacent_count z).le)).trans (Nat.mul_le_mul_right _ hS)
  let A := cellEvent s T ∪ E
  have hA : MeasurableSet A := (measurable_cellEvent s T).union hE
  let μ := harmonicMeasure D p
  have : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ (hf.mono hsub p)
  have hpA : μ A ≤ m+δ := (measure_union_le _ _).trans (add_le_add (hOld T hT) hex)
  have hpoint : ∀ᵐ x ∂μ, harmonicMeasure U x (cellEvent s S) ≤
      A.indicator (fun _ => (1:ENNReal)) x + ε := by
    filter_upwards [hmove] with x hx
    by_cases h : x ∈ A
    · have : IsProbabilityMeasure (harmonicMeasure U x) := firstExitLaw_isProbabilityMeasure hU _ (hf x)
      simpa only [Set.indicator_of_mem h] using
        ((prob_le_one (μ := harmonicMeasure U x) (s := cellEvent s S)).trans (le_add_right le_rfl))
    · rw [Set.indicator_of_notMem h, zero_add]
      have he : x ∉ E := fun hm => h (Or.inr hm)
      apply le_trans (measure_mono ?_) (hx he)
      intro y hy
      change s < dist y x
      by_contra! hdist
      have hcoord (i : Fin n) : |x.ofLp i-y.ofLp i| ≤ s := by
        rw [dist_comm] at hdist
        exact (show |x.ofLp i-y.ofLp i| ≤ dist x y by
          simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i).trans hdist
      exact h (Or.inl (Finset.mem_biUnion.mpr ⟨cell s y.ofLp, hy, cell_adjacent hs hcoord⟩))
  rw [harmonicMeasure_nested_apply_of_ae_finite p hD hU hsub hf (measurable_cellEvent s S)]
  apply le_trans (lintegral_mono_ae hpoint)
  rw [lintegral_add_left (measurable_const.indicator hA), lintegral_indicator hA]
  simpa using add_le_add_left hpA ε

/-- No flux enters the marked footprint from its complement when the entire
outward change is confined to it. The estimate permits leakage out of the
footprint and is expressed in unnormalized harmonic mass. -/
theorem nested_root_grid_transfer_of_ae_finite {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hp : p ∈ D) (hf : FiniteExits U) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (B E : Set (Ambient n)) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hfoot : U \ D ⊆ B) {m δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hOld : ∀ T : Finset (Grid n), T.card ≤ k * 3^n →
      harmonicMeasure D p (B ∩ cellEvent s T) ≤ m)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (S : Finset (Grid n)) (hS : S.card ≤ k) :
    harmonicMeasure U p (B ∩ cellEvent s S) ≤ m+δ+ε := by
  classical
  let T := S.biUnion adjacent
  have hT : T.card ≤ k*3^n := (Finset.card_biUnion_le_card_mul S adjacent _
    (fun z _ => (adjacent_count z).le)).trans (Nat.mul_le_mul_right _ hS)
  let A := (B ∩ cellEvent s T) ∪ E
  have hA : MeasurableSet A := (hB.inter (measurable_cellEvent s T)).union hE
  let μ := harmonicMeasure D p
  have : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ (hf.mono hsub p)
  have hpA : μ A ≤ m+δ := (measure_union_le _ _).trans (add_le_add (hOld T hT) hex)
  have hbdry : ∀ᵐ x ∂μ, x ∈ frontier D := mem_ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)
  have hpoint : ∀ᵐ x ∂μ, harmonicMeasure U x (B ∩ cellEvent s S) ≤
      A.indicator (fun _ => (1:ENNReal)) x + ε := by
    filter_upwards [hmove,hbdry] with x hx hxD
    by_cases hxB : x ∈ B
    · by_cases h : x ∈ A
      · have : IsProbabilityMeasure (harmonicMeasure U x) := firstExitLaw_isProbabilityMeasure hU _ (hf x)
        simp only [Set.indicator_of_mem h]
        exact (prob_le_one (μ := harmonicMeasure U x)).trans (le_add_right le_rfl)
      · rw [Set.indicator_of_notMem h, zero_add]
        apply le_trans (measure_mono ?_) (hx hxB (fun he => h (Or.inr he)))
        intro y hy
        change s < dist y x
        by_contra! hdist
        have hcoord (i : Fin n) : |x.ofLp i-y.ofLp i| ≤ s := by
          rw [dist_comm] at hdist
          exact (show |x.ofLp i-y.ofLp i| ≤ dist x y by
            simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i).trans hdist
        exact h (Or.inl ⟨hxB, Finset.mem_biUnion.mpr ⟨cell s y.ofLp, hy.2, cell_adjacent hs hcoord⟩⟩)
    · have hnotD : x ∉ D := by
        rw [frontier, hD.interior_eq] at hxD
        exact hxD.2
      have hnotU : x ∉ U := fun hu => hxB (hfoot ⟨hu,hnotD⟩)
      rw [harmonicMeasure_of_notMem hU hnotU, Measure.dirac_apply' _ (hB.inter (measurable_cellEvent s S))]
      simp [hxB]
  rw [harmonicMeasure_nested_apply_of_ae_finite p hD hU hsub hf (hB.inter (measurable_cellEvent s S))]
  apply le_trans (lintegral_mono_ae hpoint)
  rw [lintegral_add_left (measurable_const.indicator hA), lintegral_indicator hA]
  simpa using add_le_add_left hpA ε

/-- At most the mass of the old seam strip plus the continuation error can
leak out of a protected footprint. This supplies the denominator when
normalizing the new root flux to a probability. -/
theorem retained_root_mass_of_ae_finite {n : ℕ} (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hf : FiniteExits U) {s : ℝ} (B E : Set (Ambient n))
    (hB : MeasurableSet B) (hE : MeasurableSet E) {δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hclear : ∀ x ∈ B, x ∉ E → closedBall x s ⊆ B)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε) :
    harmonicMeasure D p B ≤ harmonicMeasure U p B + δ + ε := by
  classical
  let μ := harmonicMeasure D p
  have : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ (hf.mono hsub p)
  have hpt : ∀ᵐ x ∂μ, B.indicator (fun _ => (1:ENNReal)) x ≤
      harmonicMeasure U x B + E.indicator (fun _ => (1:ENNReal)) x + ε := by
    filter_upwards [hmove] with x hx
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE]
        exact (le_add_left le_rfl).trans (le_add_right le_rfl)
      · rw [Set.indicator_of_notMem hxE, add_zero]
        have : IsProbabilityMeasure (harmonicMeasure U x) := firstExitLaw_isProbabilityMeasure hU _ (hf x)
        have hm := prob_add_prob_compl (μ := harmonicMeasure U x) hB
        rw [← hm]
        apply add_le_add_right
        apply le_trans (measure_mono ?_) (hx hxB hxE)
        intro y hy
        change s < dist y x
        exact lt_of_not_ge (fun hle => hy (hclear x hxB hxE hle))
    · rw [Set.indicator_of_notMem hxB]
      exact bot_le
  have h := lintegral_mono_ae hpt
  rw [lintegral_indicator hB, lintegral_add_right _ measurable_const,
    lintegral_add_right _ (measurable_const.indicator hE), lintegral_indicator hE] at h
  rw [harmonicMeasure_nested_apply_of_ae_finite p hD hU hsub hf hB]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, measure_univ, mul_one] at h
  exact h.trans (add_le_add_left (add_le_add_right hex _) _)

theorem nested_grid_transfer {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hb : Bornology.IsBounded U) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (E : Set (Ambient n)) (hE : MeasurableSet E) {m δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hOld : ∀ T : Finset (Grid n), T.card ≤ k * 3^n →
      harmonicMeasure D p (cellEvent s T) ≤ m)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (S : Finset (Grid n)) (hS : S.card ≤ k) :
    harmonicMeasure U p (cellEvent s S) ≤ m+δ+ε :=
  nested_grid_transfer_of_ae_finite p hD hU hsub (finiteExits_of_bounded hn hb) hs E hE hex hOld hmove S hS

theorem nested_root_grid_transfer {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hp : p ∈ D) (hb : Bornology.IsBounded U) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (B E : Set (Ambient n)) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hfoot : U \ D ⊆ B) {m δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hOld : ∀ T : Finset (Grid n), T.card ≤ k * 3^n →
      harmonicMeasure D p (B ∩ cellEvent s T) ≤ m)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (S : Finset (Grid n)) (hS : S.card ≤ k) :
    harmonicMeasure U p (B ∩ cellEvent s S) ≤ m+δ+ε :=
  nested_root_grid_transfer_of_ae_finite p hD hU hsub hp (finiteExits_of_bounded hn hb) hs B E hB hE hfoot hex hOld hmove S hS

theorem retained_root_mass {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hb : Bornology.IsBounded U) {s : ℝ} (B E : Set (Ambient n))
    (hB : MeasurableSet B) (hE : MeasurableSet E) {δ ε : ENNReal}
    (hex : harmonicMeasure D p E ≤ δ)
    (hclear : ∀ x ∈ B, x ∉ E → closedBall x s ⊆ B)
    (hmove : ∀ᵐ x ∂harmonicMeasure D p, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε) :
    harmonicMeasure D p B ≤ harmonicMeasure U p B + δ + ε :=
  retained_root_mass_of_ae_finite p hD hU hsub (finiteExits_of_bounded hn hb) B E hB hE hex hclear hmove

end ABG5
