module

public import ABG5.CapHoles
public import ABG5.Cap
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
namespace ABG5
open Harmonic Set Metric

/-- The fluid after finitely many generations of outward insertions. -/
def resetStage {E ι : Type*} (F : Set E) (P : ℕ → ι → Set E) : ℕ → Set E
  | 0 => F
  | j+1 => resetStage F P j ∪ ⋃ i, P j i

/-- The repeated phase obtained by taking the union of the finite stages. -/
def repeatedResetFluid {E ι : Type*} (F : Set E) (P : ℕ → ι → Set E) : Set E :=
  ⋃ j, resetStage F P j

/-- Each point of the repeated phase either is old fluid or belongs to a
specific finite generation and inserted site. Accumulation points of its
closure are treated by the separate distance estimate. -/
theorem mem_repeatedResetFluid_iff {E ι : Type*} (F : Set E) (P : ℕ → ι → Set E)
    (x : E) : x ∈ repeatedResetFluid F P ↔ x ∈ F ∨ ∃ j i, x ∈ P j i := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    induction j with
    | zero => exact Or.inl hj
    | succ j ih =>
      rcases hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hj
        exact Or.inr ⟨j, i, hi⟩
  · rintro (h | ⟨j, i, hi⟩)
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨j+1, Or.inr (mem_iUnion.mpr ⟨i, hi⟩)⟩

theorem repeatedResetFluid_open {E ι : Type*} [TopologicalSpace E] (F : Set E)
    (P : ℕ → ι → Set E) (hF : IsOpen F) (hP : ∀ j i, IsOpen (P j i)) :
    IsOpen (repeatedResetFluid F P) := by
  apply isOpen_iUnion
  intro j
  induction j with
  | zero => exact hF
  | succ j ih => exact ih.union (isOpen_iUnion (hP j))

/-- A one-generation replacement by tilted copies. Old planar feet only
need to belong to the closed old phase. -/
theorem inserted_foot {E ι : Type*} [PseudoMetricSpace E] (D : Set E)
    (P A : ι → Set E) (T : ι → E → E) {R s : ℝ} (hs : 0 ≤ s)
    (hshape : ∀ i u, u ∈ P i → ∃ v ∈ A i, dist u v ≤ R)
    (hlip : ∀ i u v, dist (T i u) (T i v) ≤ s*dist u v)
    (hfoot : ∀ i, T i '' A i ⊆ closure D) (y : E) (hy : y ∈ D ∪ ⋃ i, T i '' P i) :
    ∃ z ∈ closure D, dist y z ≤ max 0 (s*R) := by
  rcases hy with hold | hnew
  · exact ⟨y,subset_closure hold,by simp⟩
  · obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hnew
    obtain ⟨v,hv,hh⟩ := hshape i u hu
    exact ⟨T i v,hfoot i ⟨v,hv,rfl⟩,
      ((hlip i u v).trans (mul_le_mul_of_nonneg_left hh hs)).trans (le_max_right ..)⟩

/-- The finite-stage union exhausts the old fluid together with all
insertions. The bound applies to every point in every stage. -/
theorem inserted_generation_step {E ι : Type*} [PseudoMetricSpace E]
    (D : ℕ → Set E) (P A : ℕ → ι → Set E) (T : ℕ → ι → E → E)
    {R s q : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hcover : ∀ j, D (j+1) ⊆ D j ∪ ⋃ i, T j i '' P j i)
    (hshape : ∀ j i u, u ∈ P j i → ∃ v ∈ A j i, dist u v ≤ R)
    (hlip : ∀ j i u v, dist (T j i u) (T j i v) ≤ (s*q^j)*dist u v)
    (hfoot : ∀ j i, T j i '' A j i ⊆ closure (D j)) :
    ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ (s*R)*q^j := by
  intro j y hy
  obtain ⟨v, hv, hd⟩ := inserted_foot (D j) (P j) (A j) (T j)
    (mul_nonneg hs (pow_nonneg hq j)) (hshape j) (hlip j) (hfoot j) y (hcover j hy)
  rw [max_eq_right (by positivity : 0 ≤ s*q^j*R)] at hd
  exact ⟨v, hv, hd.trans_eq (by ring)⟩

/-- Physical reset words give the generation step via the exact product
of their similarity ratios. The first reset size is the initial side s. -/
theorem inserted_generation_step_of_reset_words {E ι : Type*} [PseudoMetricSpace E]
    (D : ℕ → Set E) (P A : ℕ → ι → Set E) (T : ℕ → ι → E → E)
    (word : ℕ → ι → List ℝ) {R s q : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hcover : ∀ j, D (j+1) ⊆ D j ∪ ⋃ i, T j i '' P j i)
    (hshape : ∀ j i u, u ∈ P j i → ∃ v ∈ A j i, dist u v ≤ R)
    (hdepth : ∀ j i, (word j i).length = j)
    (hratios : ∀ j i b, b ∈ word j i → 0 ≤ b ∧ b ≤ q)
    (hlip : ∀ j i u v, dist (T j i u) (T j i v) ≤ resetSide s (word j i)*dist u v)
    (hfoot : ∀ j i, T j i '' A j i ⊆ closure (D j)) :
    ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ (s*R)*q^j := by
  apply inserted_generation_step D P A T hR hs hq hcover hshape _ hfoot
  intro j i u v
  have hratio := (reset_decay (word j i) hs hq (hratios j i)).2
  rw [hdepth j i] at hratio
  exact (hlip j i u v).trans (mul_le_mul_of_nonneg_right hratio dist_nonneg)

/-- For the actual repeated union, the one-generation placement bound
follows from the recursive definition of the stages and the word scales. -/
theorem resetStage_step_of_reset_words {E ι : Type*} [PseudoMetricSpace E]
    (F : Set E) (P A : ℕ → ι → Set E) (T : ℕ → ι → E → E)
    (word : ℕ → ι → List ℝ) {R s q : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hshape : ∀ j i u, u ∈ P j i → ∃ v ∈ A j i, dist u v ≤ R)
    (hdepth : ∀ j i, (word j i).length = j)
    (hratios : ∀ j i b, b ∈ word j i → 0 ≤ b ∧ b ≤ q)
    (hlip : ∀ j i u v, dist (T j i u) (T j i v) ≤ resetSide s (word j i)*dist u v)
    (hfoot : ∀ j i, T j i '' A j i ⊆ closure (resetStage F (fun h k => T h k '' P h k) j)) :
    ∀ j y, y ∈ resetStage F (fun h k => T h k '' P h k) (j+1) →
      ∃ v ∈ closure (resetStage F (fun h k => T h k '' P h k) j),
        dist y v ≤ (s*R)*q^j :=
  inserted_generation_step_of_reset_words (resetStage F (fun h k => T h k '' P h k))
    P A T word hR hs hq (fun _ => le_rfl) hshape hdepth hratios hlip hfoot

/-- No infinite address selection is required for an accumulating outward
construction. One physical displacement estimate per generation controls every
point of the closure of all finite stages, including accumulation points. -/
theorem generation_shadow {n : ℕ} (D : ℕ → Set (Ambient n)) (h₀ : (D 0).Nonempty)
    {H q : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ q) (hq' : q < 1)
    (step : ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ H*q^j)
    (y : Ambient n) (hy : y ∈ closure (⋃ j, D j)) :
    ∃ z ∈ closure (D 0), dist z y ≤ H/(1-q) := by
  let B := H/(1-q)
  have hB : 0 ≤ B := div_nonneg hH (sub_nonneg.mpr hq'.le)
  have hbase : B*(1-q)=H := div_mul_cancel₀ H (sub_ne_zero.mpr hq'.ne')
  have hl : ∀ j y, y ∈ D j → infDist y (D 0) ≤ B*(1-q^j) := by
    intro j
    induction j with
    | zero =>
      intro y hy
      simp [infDist_zero_of_mem hy]
    | succ j ih =>
      intro y hy
      obtain ⟨v,hv,hd⟩ := step j y hy
      have hcol : closure (D j) ⊆ {v | infDist v (D 0) ≤ B*(1-q^j)} :=
        closure_minimal (fun v h => ih v h) (isClosed_le (continuous_infDist_pt _) continuous_const)
      calc
        _ ≤ infDist v (D 0)+dist y v := infDist_le_infDist_add_dist
        _ ≤ B*(1-q^j) + H*q^j := add_le_add (hcol hv) hd
        _ = B*(1-q^(j+1)) := by rw [← hbase,pow_succ]; ring
  have hUnion : (⋃ j, D j) ⊆ {u | infDist u (D 0) ≤ B} := by
    intro u hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    exact (hl j u hj).trans (by nlinarith [mul_nonneg hB (pow_nonneg hq j)])
  have hFinal : infDist y (D 0) ≤ B :=
    closure_minimal hUnion (isClosed_le (continuous_infDist_pt _) continuous_const) hy
  obtain ⟨z,hz,hEq⟩ := exists_mem_closure_infDist_eq_dist h₀ y
  exact ⟨z,hz,by rwa [dist_comm,← hEq]⟩

theorem generation_hole_scales {n : ℕ} (D : ℕ → Set (Ambient n)) (h₀ : (D 0).Nonempty)
    {H q : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ q) (hq' : q < 1)
    (step : ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ H*q^j)
    {U : Set (Ambient n)} (hU : U ⊆ closure (⋃ j, D j)) {x : Ambient n}
    {a r L : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hL : 1 ≤ L)
    (K : ℕ) (hold : HoleScales (D 0) x a r L K) (budget : H/(1-q) ≤ a*r/2) :
    HoleScales U x (a/2) r L K :=
  hole_scales_of_shadow ha hr hL K hold budget
    (fun y hy => generation_shadow D h₀ hH hq hq' step y (hU hy))

/-- An initial lower-coordinate bound is inherited by the repeated
domain up to the same total reset displacement. This suffices for a.s.
finite Brownian exits, even when all the stages are unbounded. -/
theorem finiteExits_of_generation_shadow {n : ℕ} (D : ℕ → Set (Ambient n))
    (h₀ : (D 0).Nonempty) {H q : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ q) (hq' : q < 1)
    (step : ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ H*q^j)
    {U : Set (Ambient n)} (hU : U ⊆ closure (⋃ j, D j))
    (i : Fin n) {b : ℝ} (hfloor : ∀ z ∈ D 0, b ≤ z i) : FiniteExits U := by
  apply finiteExits_of_lower_coordinate i (a := b-H/(1-q))
  intro y hy
  obtain ⟨z, hz, hd⟩ := generation_shadow D h₀ hH hq hq' step y (hU hy)
  have hclosed : closure (D 0) ⊆ {z : Ambient n | b ≤ z i} :=
    closure_minimal (fun z hz => hfloor z hz)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
  have hz' : b ≤ z i := hclosed hz
  have hcoord : |z i-y i| ≤ dist z y := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le z y i
  linarith [(le_abs_self (z i-y i)).trans (hcoord.trans hd)]

end ABG5
