module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! The finite half-open octadic grid on the centered unit cube in dimension three. -/

@[expose] public section
namespace ABG4.TerminalOctadicGrid

open MeasureTheory Set

abbrev Point := EuclideanSpace ℝ (Fin 3)

abbrev Alphabet (m : ℕ) := Fin 3 → Fin (2 * 8 ^ m)

abbrev Color := Fin 3 → Fin 3

noncomputable def radius (m : ℕ) : ℝ := ((8 : ℝ) ^ m)⁻¹

theorem radius_pos (m : ℕ) : 0 < radius m := by
  unfold radius
  positivity

/-- The three-dimensional half-open cube with coordinates in `[-1,1)`. -/
def cube : Set Point := {x | ∀ i : Fin 3, x.ofLp i ∈ Ico (-1 : ℝ) 1}

theorem measurableSet_cube : MeasurableSet cube := by
  have h : cube = ⋂ i : Fin 3, (fun x : Point => x.ofLp i) ⁻¹' Ico (-1 : ℝ) 1 := by
    ext x
    simp [cube]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

theorem width_count_pos (m : ℕ) : 0 < 2 * 8 ^ m := by positivity

def boundedIndex (m : ℕ) (k : ℤ) : Fin (2 * 8 ^ m) :=
  if h : k.toNat < 2 * 8 ^ m then ⟨k.toNat, h⟩ else ⟨0, width_count_pos m⟩

/-- Integer floor labels on `cube`, extended measurably to all of Euclidean space.
In a coordinate outside the index range the label is set to zero. -/
noncomputable def label (m : ℕ) (x : Point) : Alphabet m := fun i =>
  boundedIndex m ⌊(x.ofLp i + 1) / radius m⌋

theorem measurable_label (m : ℕ) : Measurable (label m) := by
  apply Measurable.of_eval
  intro i
  change Measurable (boundedIndex m ∘ Int.floor ∘ (fun x : Point => (x.ofLp i + 1) / radius m))
  exact (measurable_of_countable (boundedIndex m)).comp <|
    Int.measurable_floor.comp <|
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.add_const 1).div_const _

theorem measurableSet_label_fiber (m : ℕ) (a : Alphabet m) :
    MeasurableSet (label m ⁻¹' {a}) :=
  (measurableSet_singleton a).preimage (measurable_label m)

@[simp] theorem card_alphabet (m : ℕ) : Fintype.card (Alphabet m) = (2 * 8 ^ m) ^ 3 := by
  rw [Fintype.card_pi_const, Fintype.card_fin]

theorem count_mul_radius (m : ℕ) : ((2 * 8 ^ m : ℕ) : ℝ) * radius m = 2 := by
  push_cast
  unfold radius
  rw [mul_assoc, mul_inv_cancel₀ (by positivity : (8 : ℝ) ^ m ≠ 0), mul_one]

/-- The two scaled endpoints of the cell selected by the floor rule. -/
theorem label_halfOpen {m : ℕ} {x : Point} (hx : x ∈ cube) (i : Fin 3) :
    ((label m x i).val : ℝ) * radius m ≤ x.ofLp i + 1 ∧
      x.ofLp i + 1 < (((label m x i).val : ℝ) + 1) * radius m := by
  let s := (x.ofLp i + 1) / radius m
  have rpos := radius_pos m
  have hs0 : 0 ≤ s := div_nonneg (by linarith only [(hx i).1]) rpos.le
  have hsN : s < ((2 * 8 ^ m : ℕ) : ℝ) := by
    change (x.ofLp i + 1) / radius m < _
    rw [div_lt_iff₀ rpos]
    rw [count_mul_radius]
    linarith only [(hx i).2]
  have hfloor0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.2 hs0
  have hfloorCast : (⌊s⌋.toNat : ℤ) = ⌊s⌋ := Int.toNat_of_nonneg hfloor0
  have hfloorNInt : ⌊s⌋ < ((2 * 8 ^ m : ℕ) : ℤ) := by
    apply Int.floor_lt.2
    exact_mod_cast hsN
  have hfloorN : ⌊s⌋.toNat < 2 * 8 ^ m := by omega
  have hlabel : (label m x i).val = ⌊s⌋.toNat := by
    change (boundedIndex m ⌊s⌋).val = _
    simp only [boundedIndex, dite_eq_left hfloorN]
  have hlabelCast : ((label m x i).val : ℝ) = (⌊s⌋ : ℝ) := by
    rw [hlabel]
    exact_mod_cast hfloorCast
  rw [hlabelCast]
  exact ⟨(le_div_iff₀ rpos).1 (Int.floor_le s), (div_lt_iff₀ rpos).1 (Int.lt_floor_add_one s)⟩

/-- Within the cube, label equality is equivalent to membership of the selected half-open cell. -/
theorem label_eq_iff {m : ℕ} {x : Point} (hx : x ∈ cube) (a : Alphabet m) :
    label m x = a ↔ ∀ i : Fin 3,
      ((a i).val : ℝ) * radius m ≤ x.ofLp i + 1 ∧
        x.ofLp i + 1 < (((a i).val : ℝ) + 1) * radius m := by
  constructor
  · rintro rfl i
    exact label_halfOpen hx i
  · intro h
    funext i
    have hf : ⌊(x.ofLp i + 1) / radius m⌋ = ((a i).val : ℤ) := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨(le_div_iff₀ (radius_pos m)).2 (h i).1,
        (div_lt_iff₀ (radius_pos m)).2 (h i).2⟩
    change boundedIndex m ⌊(x.ofLp i + 1) / radius m⌋ = a i
    rw [hf]
    apply Fin.ext
    simp [boundedIndex, (a i).isLt]

/-- Every label is attained by the lower corner of its cell in the cube. -/
theorem surjOn_label (m : ℕ) : Set.SurjOn (label m) cube Set.univ := by
  intro a _
  let x : Point := WithLp.toLp 2 fun i => ((a i).val : ℝ) * radius m - 1
  have hx : x ∈ cube := by
    intro i
    change -1 ≤ ((a i).val : ℝ) * radius m - 1 ∧ ((a i).val : ℝ) * radius m - 1 < 1
    have hlt : ((a i).val : ℝ) < ((2 * 8 ^ m : ℕ) : ℝ) := by exact_mod_cast (a i).isLt
    have hp := mul_lt_mul_of_pos_right hlt (radius_pos m)
    rw [count_mul_radius] at hp
    exact ⟨by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (a i).val) (radius_pos m).le],
      by linarith only [hp]⟩
  refine ⟨x, hx, (label_eq_iff hx a).2 fun i => ?_⟩
  change ((a i).val : ℝ) * radius m ≤ ((a i).val : ℝ) * radius m - 1 + 1 ∧
      ((a i).val : ℝ) * radius m - 1 + 1 < (((a i).val : ℝ) + 1) * radius m
  constructor <;> linarith only [radius_pos m]

/-- Two labels have the same color exactly when their coordinates have equal residues mod 3. -/
def color {m : ℕ} (a : Alphabet m) : Color := fun i => Fin.ofNat 3 (a i).val

@[simp] theorem card_color : Fintype.card Color = 27 := by
  rw [Fintype.card_pi_const, Fintype.card_fin]
  rfl

/-- A coordinate index gap of `k+1` forces distance strictly greater than `k` grid widths. -/
theorem mul_radius_lt_dist_of_index_gap {m k : ℕ} {x y : Point} (hx : x ∈ cube)
    (hy : y ∈ cube) (i : Fin 3) (hgap : (label m x i).val + k + 1 ≤ (label m y i).val) :
    (k : ℝ) * radius m < dist x y := by
  have hcast : ((label m x i).val : ℝ) + (k : ℝ) + 1 ≤ (label m y i).val := by
    exact_mod_cast hgap
  have hmul := mul_le_mul_of_nonneg_right hcast (radius_pos m).le
  have hcoord : (k : ℝ) * radius m < y.ofLp i - x.ofLp i := by
    linarith only [hmul, (label_halfOpen (m := m) hx i).2, (label_halfOpen (m := m) hy i).1]
  calc
    _ < y.ofLp i - x.ofLp i := hcoord
    _ ≤ dist (x.ofLp i) (y.ofLp i) := by
      rw [dist_comm, Real.dist_eq]
      exact le_abs_self _
    _ ≤ dist x y := PiLp.dist_apply_le x y i

/-- Distinct equally colored cells in the cube are separated by at least two grid widths. -/
theorem dist_ge_of_color_eq {m : ℕ} {x y : Point} (hx : x ∈ cube) (hy : y ∈ cube)
    (hne : label m x ≠ label m y) (hc : color (label m x) = color (label m y)) :
    2 * radius m ≤ dist x y := by
  have hcoord : ∃ i : Fin 3, (label m x i).val ≠ (label m y i).val := by
    by_contra! h
    exact hne (funext fun i => Fin.ext (h i))
  obtain ⟨i, hi⟩ := hcoord
  have hres := congrArg (fun c : Color => (c i).val) hc
  change (label m x i).val % 3 = (label m y i).val % 3 at hres
  rcases lt_or_gt_of_ne hi with hxy | hyx
  · have hgap : (label m x i).val + 2 + 1 ≤ (label m y i).val := by omega
    exact le_of_lt (mul_radius_lt_dist_of_index_gap hx hy i hgap)
  · have hgap : (label m y i).val + 2 + 1 ≤ (label m x i).val := by omega
    rw [dist_comm]
    exact le_of_lt (mul_radius_lt_dist_of_index_gap hy hx i hgap)

/-- Grid-scale open balls centered in distinct equally colored cells are disjoint. -/
theorem disjoint_ball_of_color_eq {m : ℕ} {x y : Point} (hx : x ∈ cube) (hy : y ∈ cube)
    (hne : label m x ≠ label m y) (hc : color (label m x) = color (label m y)) :
    Disjoint (Metric.ball x (radius m)) (Metric.ball y (radius m)) := by
  apply Metric.ball_disjoint_ball
  rw [← two_mul]
  exact dist_ge_of_color_eq hx hy hne hc

/-- Candidate cells with coordinate index offsets between `-k` and `k`.
Offsets outside the finite grid can repeat the zero coordinate label. -/
def nearby (m k : ℕ) (a : Alphabet m) : Finset (Alphabet m) :=
  Finset.univ.image fun u : Fin 3 → Fin (2 * k + 1) => fun i =>
    boundedIndex m (((a i).val : ℤ) + ((u i).val : ℤ) - (k : ℤ))

theorem card_nearby_le (m k : ℕ) (a : Alphabet m) : (nearby m k a).card ≤ (2 * k + 1) ^ 3 := by
  unfold nearby
  exact Finset.card_image_le.trans (by simp)

/-- Points at most `k` grid widths apart lie in cells on each other's candidate lists. -/
theorem label_mem_nearby {m k : ℕ} {x y : Point} (hx : x ∈ cube) (hy : y ∈ cube)
    (h : dist x y ≤ (k : ℝ) * radius m) : label m x ∈ nearby m k (label m y) := by
  have hw {z w : Point} (hz : z ∈ cube) (hw : w ∈ cube)
      (hd : dist w z ≤ (k : ℝ) * radius m) (i : Fin 3) :
      (label m z i).val ≤ (label m w i).val + k := by
    by_contra! hgt
    have hgap : (label m w i).val + k + 1 ≤ (label m z i).val := by omega
    exact (not_lt_of_ge hd) (mul_radius_lt_dist_of_index_gap hw hz i hgap)
  let u : Fin 3 → Fin (2 * k + 1) := fun i =>
    ⟨(label m x i).val + k - (label m y i).val, by
      have hxy := hw hx hy (by simpa only [dist_comm] using h) i
      omega⟩
  refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
  funext i
  apply Fin.ext
  have hnat : (label m y i).val + (u i).val = (label m x i).val + k := by
    have hyx := hw hy hx h i
    change (label m y i).val + ((label m x i).val + k - (label m y i).val) = _
    omega
  have hInt : ((label m y i).val : ℤ) + ((u i).val : ℤ) - (k : ℤ) =
      ((label m x i).val : ℤ) := by omega
  change (boundedIndex m (((label m y i).val : ℤ) + ((u i).val : ℤ) - (k : ℤ))).val = _
  rw [hInt]
  simp [boundedIndex, (label m x i).isLt]

end ABG4.TerminalOctadicGrid
