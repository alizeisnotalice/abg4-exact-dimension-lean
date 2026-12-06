module

public import ABG5.Geometry
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace ABG5
open scoped BigOperators

/-- The trace of a homothetically swept old facet is planar on each affine cap
bin, with no division by the cap amplitude. The tip is allowed. -/
theorem planar_cap {ι : Type*} [Fintype ι] (v u center : ι → ℝ) {c l α β y : ℝ}
    (hface : ∑ i, v i*u i = c) :
    ∑ i, v i*((center i+l*(α*y+β)*u i)-center i) - l*c*α*y = l*c*β := by
  have hsum : ∑ i, v i*((center i+l*(α*y+β)*u i)-center i) =
      l*(α*y+β) * ∑ i, v i*u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hface]
  ring

/-- For positive amplitude the inverse homothety sends the swept plane back
to the original facet plane. -/
theorem inverse_cap_plane {ι : Type*} [Fintype ι] (v x center : ι → ℝ) {c scale : ℝ}
    (hscale : scale ≠ 0) (hx : ∑ i, v i*(x i-center i) = c*scale) :
    ∑ i, v i*((x i-center i)/scale) = c := by
  simp only [← mul_div_assoc, ← Finset.sum_div, hx, mul_div_cancel_right₀ _ hscale]

/-- The coordinates of the nested sites reset by composition of similarities:
the scalar side ratio on a word is the exact product of all its local ratios. -/
def resetSide : ℝ → List ℝ → ℝ
  | s, [] => s
  | s, r :: word => resetSide (s*r) word

theorem resetSide_eq (s : ℝ) (word : List ℝ) :
    resetSide s word = s*word.prod := by
  induction word generalizing s with
  | nil => simp [resetSide]
  | cons a l ih => simp [resetSide, ih, mul_assoc]

theorem reset_decay (word : List ℝ) {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hr : ∀ r ∈ word, 0 ≤ r ∧ r ≤ q) :
    0 ≤ resetSide s word ∧ resetSide s word ≤ s*q^word.length := by
  induction word generalizing s with
  | nil => simpa [resetSide] using hs
  | cons r l ih =>
    obtain ⟨hr₀,hrq⟩ := hr r List.mem_cons_self
    obtain ⟨h0,h1⟩ := ih (mul_nonneg hs hr₀) (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    refine ⟨h0, h1.trans ?_⟩
    simp only [List.length_cons, pow_succ]
    calc (s*r)*q^l.length ≤ (s*q)*q^l.length :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrq hs) (pow_nonneg hq _)
         _ = _ := by ring

end ABG5
