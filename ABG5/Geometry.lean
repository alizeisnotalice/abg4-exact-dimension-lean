module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ABG5

open Set
open scoped BigOperators

/-- Length of a clipped, labelled coordinate interval, including a dormant interval. -/
def clipped (s a : ℝ) (j : ℕ) : ℝ := max 0 (min s (a - j*s))

theorem clipped_telescopes {s a : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    clipped s a j = min a ((j+1:ℕ)*s) - min a ((j:ℝ)*s) := by
  push_cast
  rw [add_mul, one_mul]
  unfold clipped
  rcases le_total a ((j:ℝ)*s) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : a ≤ j*s+s),
      min_eq_right (by linarith : a-j*s ≤ s), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h]
    rcases le_total a (j*s+s) with h' | h'
    · rw [min_eq_left h', min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right h', min_eq_left (by linarith), max_eq_right hs]
      ring

theorem sum_clipped {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (J : ℕ) :
    ∑ j ∈ Finset.range J, clipped s a j = min a (J*s) := by
  induction J with
  | zero => simp [min_eq_right ha]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, clipped_telescopes hs]
    ring

/-- Exact partition volume in any dimension, with separate coordinate cutoffs. -/
theorem frame_volume {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (J : ι → ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i) (hJ : ∀ i, w i ≤ J i * s) :
    ∑ j ∈ Fintype.piFinset (fun i => Finset.range (J i)),
      ∏ i, clipped s (w i) (j i) = ∏ i, w i := by
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_congr rfl fun i _ => (sum_clipped hs (hw i) (J i)).trans
    (min_eq_left (hJ i))

/-- At a tie, the last full cell persists on both sides, the next remainder
vanishes at the tie, and a width increment smaller than the pitch opens it. -/
theorem tie {s δ : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ δ) (hds : δ ≤ s) (m : ℕ) :
    clipped s ((m+1:ℕ)*s) m = s ∧
    clipped s ((m+1:ℕ)*s-δ) m = s-δ ∧
    clipped s ((m+1:ℕ)*s+δ) m = s ∧
    clipped s ((m+1:ℕ)*s) (m+1) = 0 ∧
    clipped s ((m+1:ℕ)*s+δ) (m+1) = δ := by
  unfold clipped
  push_cast
  rw [add_mul, one_mul]
  have h₁ : (m:ℝ)*s+s-m*s = s := by ring
  have h₂ : (m:ℝ)*s+s-δ-m*s = s-δ := by ring
  have h₃ : (m:ℝ)*s+s+δ-m*s = s+δ := by ring
  have h₄ : (m:ℝ)*s+s+δ-(m*s+s) = δ := by ring
  simp [h₁, h₂, h₃, h₄, min_eq_right hds, min_eq_right hs,
    min_eq_right (by linarith : s-δ ≤ s), min_eq_left (by linarith : s ≤ s+δ),
    max_eq_right hs, max_eq_right hd, max_eq_right (by linarith : 0 ≤ s-δ)]

section Frame
variable {ι : Type*} [Fintype ι] [Nonempty ι]

structure Box (ι : Type*) where
  corner : ι → ℝ
  width : ι → ℝ

noncomputable def pitch (b : Box ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty b.width

noncomputable def subdivide (b : Box ι) (j : ι → ℕ) : Box ι where
  corner i := b.corner i + (j i : ℝ) * pitch b
  width i := clipped (pitch b) (b.width i) (j i)

/-- Ties retain even the zero-width labels, so the same word can be followed. -/
noncomputable def follow : Box ι → List (ι → ℕ) → Box ι
  | b, [] => b
  | b, j :: rest => follow (subdivide b j) rest

structure ContinuousBox {X : Type*} [TopologicalSpace X] (b : X → Box ι) : Prop where
  corner : ∀ i, Continuous (fun x => (b x).corner i)
  width : ∀ i, Continuous (fun x => (b x).width i)

theorem continuous_pitch {X : Type*} [TopologicalSpace X] {b : X → Box ι}
    (h : ContinuousBox b) : Continuous (fun x => pitch (b x)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => h.width i)

theorem continuous_subdivide {X : Type*} [TopologicalSpace X] {b : X → Box ι}
    (h : ContinuousBox b) (j : ι → ℕ) : ContinuousBox (fun x => subdivide (b x) j) where
  corner i := (h.corner i).add (continuous_const.mul (continuous_pitch h))
  width i := continuous_const.max ((continuous_pitch h).min
    ((h.width i).sub (continuous_const.mul (continuous_pitch h))))

theorem continuous_word {X : Type*} [TopologicalSpace X] (word : List (ι → ℕ))
    (b : X → Box ι) (h : ContinuousBox b) : ContinuousBox (fun x => follow (b x) word) := by
  induction word generalizing b with
  | nil => exact h
  | cons j rest ih => exact ih _ (continuous_subdivide h j)
end Frame

/-- Quantitative annihilator test for the horizontal panel and the d tilted
panels with unnormalized normals (-a e_i,1). -/
theorem panel_obstruction {ι : Type*} {a ε v : ℝ} {u : ι → ℝ}
    (ha : 0 < a) (hε : ε < 1) (hsmall : 2*ε < a)
    (hnormal : |v| = 1 ∨ ∃ i, |u i| = 1)
    (hflat : |v| ≤ ε) (htilt : ∀ i, |v - a*u i| ≤ ε) : False := by
  rcases hnormal with hv | ⟨i, hi⟩
  · linarith
  · have he : v - (v - a*u i) = a*u i := by ring
    have h' := abs_sub_le v 0 (v-a*u i)
    rw [he, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ha, hi, mul_one] at h'
    linarith [htilt i]

/-- On y=0, the positive angular sector excludes the spurious negative radial
ray. The half-space restores the entire old domain on its unperturbed side. -/
theorem sector_trace {Z : Type*} (G : Set (ℝ × Z)) (H : Set Z) (R c : ℝ)
    (hc : 0 < c) (hH : ∀ x z, z ∈ H → (x,z) ∈ G)
    (hcompact : ∀ x z, (x,z) ∈ G → z ∉ H → 0 < x+R) (x : ℝ) (z : Z) :
    (z ∈ H ∨ (|(0:ℝ)| < c*(x+R) ∧ (Real.sqrt ((x+R)^2+0^2)-R,z) ∈ G))
    ↔ (x,z) ∈ G := by
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_sq_eq_abs]
  constructor
  · rintro (hz | ⟨hcpos, h⟩)
    · exact hH x z hz
    · have hx : 0 < x+R := pos_of_mul_pos_right hcpos hc.le
      simpa [abs_of_pos hx] using h
  · intro h
    by_cases hz : z ∈ H
    · exact Or.inl hz
    · have hx := hcompact x z h hz
      exact Or.inr ⟨mul_pos hc hx, by simpa [abs_of_pos hx] using h⟩

end ABG5
